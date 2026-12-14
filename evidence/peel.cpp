// Alternative certificate replay: infer a valid orbit elimination order from
// missing neighbors. No solver, original verifier, or third-point keys.
#include <algorithm>
#include <array>
#include <bitset>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;
constexpr int CAP = 4096;
using Vec = array<int, 4>;
using Mask = bitset<CAP>;
using Type = pair<int, int>;
int q, L, D, n;
Vec v[CAP];
Type kind[CAP];
int diff[CAP][CAP];
Mask adj[CAP];
long long nodes = 0, roots = 0, eliminated = 0;
void check(bool ok, const char *why) {
  if (!ok)
    throw runtime_error(why);
}
int indexof(Vec a) {
  int r = 0;
  for (int i = 0; i < L; ++i)
    r = r * q + a[i];
  return r;
}
ifstream src;
int token() {
  int a = src.get();
  int b = src.get();
  check(a >= 0 && b >= 0, "short read");
  return a + (b << 8);
}
struct Case {
  vector<int> sequence;
  Mask listed;
};
map<int, map<int, Case>> tables;
vector<int> post;
void readTree(int depth) {
  check(depth > 0, "clique found");
  int t;
  while ((t = token())) {
    check(t < n, "bad label");
    post.push_back(t);
    readTree(depth - 1);
  }
  post.push_back(0);
}
map<pair<int, int>, pair<size_t, size_t>> spans;
void load() {
  while (src.peek() != EOF) {
    int b = token(), z = token(), m = token();
    check(b < n && z < n && m < n && !tables[b].count(z), "bad root");
    auto &r = tables[b][z];
    while (m--) {
      int x = token();
      check(x < n && !r.listed[x], "bad candidate");
      r.listed.set(x);
      r.sequence.push_back(x);
    }
    size_t start = post.size();
    readTree((1 << L) - 3);
    spans[{b, z}] = {start, post.size()};
    ++roots;
  }
  check(src.eof() && !src.bad(), "file error");
}
// Iterative branch replay. Bit masks are indexed by actual words.
// Accumulate the union of forbidden neighbors for each new color.
void replay(int b, int z, Case &r) {
  auto [lo, hi] = spans.at({b, z});
  int k = (1 << L) - 3;
  Mask live[14];
  live[k] = r.listed;
  for (size_t i = lo; i < hi; ++i) {
    int x = post[i];
    if (x) {
      check(k > 1 && live[k][x], "illegal branch");
      live[k].reset(x);
      live[k - 1] = live[k] & adj[x];
      --k;
    } else {
      ++nodes;
      Mask todo = live[k];
      for (int c = 1; c < k && todo.any(); ++c) {
        Mask blocked;
        for (int a : r.sequence)
          if (todo[a] && !blocked[a]) {
            todo.reset(a);
            blocked |= adj[a];
          }
      }
      check(todo.none(), "uncovered clique possibility");
      ++k;
    }
  }
  check(k == (1 << L) - 2, "unbalanced tree");
}
// Enumerate images of z by signed permutations with the optional swap
// x -> b-x. Every one of these maps preserves the two anchors as a set.
Mask orbit(int b, int z) {
  Mask out;
  Vec p = {0, 1, 2, 3};
  do {
    for (int s = 0; s < (1 << L); s++) {
      Vec x = {};
      bool ok = true;
      for (int j = 0; j < L; j++) {
        int f = (s >> j & 1) ? q - 1 : 1;
        if (f * v[b][p[j]] % q != v[b][j]) {
          ok = false;
          break;
        }
        x[j] = f * v[z][p[j]] % q;
      }
      if (ok) {
        int y = indexof(x);
        out.set(y);
        out.set(diff[b][y]);
      }
    }
  } while (next_permutation(p.begin(), p.begin() + L));
  return out;
}
void prove(int b, Type h) {
  for (int i = 0; i < n; i++) {
    adj[i].reset();
    for (int j = 0; j < n; j++)
      if (kind[diff[i][j]] >= h)
        adj[i].set(j);
  }
  Mask alive = adj[0] & adj[b];
  auto &cases = tables[b];
  map<int, Mask> orbits;
  for (auto &[z, r] : cases) {
    check(alive[z], "invalid anchor");
    replay(b, z, r);
    orbits.emplace(z, orbit(b, z));
  }
  // A certified root can be removed whenever all remaining neighbors
  // of its representative were covered. No particular order is required.
  while (alive.any()) {
    bool progress = false;
    for (auto &[z, r] : cases)
      if (alive[z]) {
        if ((alive & adj[z] & ~r.listed).any())
          continue;
        Mask group = orbits.at(z);
        check((group & alive) == group, "orbit mismatch");
        alive &= ~group;
        progress = true;
        eliminated += group.count();
      }
    check(progress, "missing orbit or cyclic omission");
  }
  tables.erase(b);
}
int main(int argc, char **argv) try {
  check(argc == 5, "q L D file");
  q = stoi(argv[1]);
  L = stoi(argv[2]);
  D = stoi(argv[3]);
  check(2 <= q && q <= 8 && (L == 2 || L == 4) && D > 0, "parameters");
  n = 1;
  for (int j = 0; j < L; j++)
    n *= q;
  set<Type> types;
  for (int i = 0; i < n; i++) {
    int a = i;
    for (int j = L - 1; j >= 0; j--) {
      v[i][j] = a % q;
      a /= q;
    }
    Vec w = v[i];
    for (int &t : w)
      t = min(t, q - t);
    sort(w.begin(), w.end());
    reverse(w.begin(), w.end());
    int norm = inner_product(w.begin(), w.end(), w.begin(), 0);
    kind[i] = {norm, -indexof(w)};
    if (norm >= D)
      types.insert(kind[i]);
  }
  for (int i = 0; i < n; i++)
    for (int j = 0; j < n; j++) {
      Vec d = {};
      for (int a = 0; a < L; a++)
        d[a] = (q + v[i][a] - v[j][a]) % q;
      diff[i][j] = indexof(d);
    }
  src.open(argv[4], ios::binary);
  check(src.good(), "open");
  load();
  for (Type t : types)
    prove(-t.second, t);
  check(tables.empty(), "extra anchors");
  cout << "PASS " << q << " " << L << " " << D << " edge_types=" << types.size()
       << " third_points=" << eliminated << " roots=" << roots
       << " nodes=" << nodes << endl;
} catch (const exception &e) {
  cerr << "REJECT " << e.what() << endl;
  return 1;
}
