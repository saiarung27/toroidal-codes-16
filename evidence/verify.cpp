// Standalone verifier. Input: q dimension threshold certificate. No search
// code.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;
void require(bool value, const char *what) {
  if (!value)
    throw runtime_error(what);
}
using Word = vector<int>;
using Edge = pair<int, int>; // increasing squared distance, decreasing
                             // representative index
int q, L, N, H;
vector<Word> words;
int number(const Word &w) {
  int v = 0;
  for (int i : w)
    v = v * q + i;
  return v;
}
Edge type(int a, int b) {
  Word w;
  int sum = 0;
  for (int i = 0; i < L; i++) {
    int delta = abs(words[a][i] - words[b][i]);
    int t = min(delta, q - delta);
    sum += t * t;
    w.push_back(t);
  }
  sort(w.begin(), w.end(), greater<int>());
  return {sum, -number(w)};
}
using Key = pair<pair<Edge, Edge>, int>;
map<pair<int, int>, vector<int>> cases;
void generate() {
  for (int b = 1; b < N; b++) {
    Edge h = type(0, b);
    if (h.first < H || -h.second != b)
      continue;
    map<int, Key> labels;
    for (int x = 1; x < N; x++) {
      Edge a = type(0, x), c = type(b, x);
      if (a > c)
        swap(a, c);
      if (a >= h)
        labels[x] = {{a, c}, x};
    }
    // Enumerate all linear signed permutations fixing b. Swaps obtained by
    // reflection b-y.
    Word perm(L);
    iota(perm.begin(), perm.end(), 0);
    do {
      for (int signs = 0; signs < (1 << L); signs++) {
        auto f = [&](int x) {
          Word w(L);
          for (int j = 0; j < L; j++) {
            int d = words[x][perm[j]];
            w[j] = ((signs >> j) & 1) ? (q - d) % q : d;
          }
          return w;
        };
        if (f(b) != words[b])
          continue;
        for (auto &item : labels) {
          Word y = f(item.first);
          int &r = item.second.second;
          r = min(r, number(y));
          for (int j = 0; j < L; j++)
            y[j] = (words[b][j] - y[j] + q) % q;
          r = min(r, number(y));
        }
      }
    } while (next_permutation(perm.begin(), perm.end()));
    for (auto &a : labels)
      if (a.first == a.second.second) {
        auto &v = cases[{b, a.first}];
        for (auto &x : labels)
          if (x.second >= a.second && type(a.first, x.first) >= h)
            v.push_back(x.first);
      }
  }
}
ifstream input;
int get16() {
  int lo = input.get(), hi = input.get();
  require(lo >= 0 && hi >= 0, "truncated");
  return lo + 256 * hi;
}
uint64_t nodes = 0, colors = 0;
vector<vector<unsigned char>> linked;
int pos[4096];
vector<int> active[17];
void verify(int k) {
  require(k >= 1, "branch completed a forbidden clique");
  ++nodes;
  auto &v = active[k];
  for (int t = get16(); t != 0; t = get16()) {
    require(t < N, "invalid vertex");
    int y = pos[t];
    auto it = find(v.begin(), v.end(), y);
    require(it != v.end(), "branch on absent vertex");
    v.erase(it);
    auto &child = active[k - 1];
    child.clear();
    for (int x : v)
      if (linked[y][x])
        child.push_back(x);
    verify(k - 1);
  }
  // First fit by individual vertices. Each class must be an independent set.
  vector<int> cls[16];
  for (int x : v) {
    int c = 0;
    for (; c < k - 1; c++) {
      bool ok = true;
      for (int y : cls[c])
        if (linked[x][y]) {
          ok = false;
          break;
        }
      if (ok)
        break;
    }
    require(c < k - 1, "insufficient coloring bound");
    cls[c].push_back(x);
    ++colors;
  }
}
int main(int argc, char **argv) try {
  require(argc == 5, "usage: verify q L D proof");
  q = stoi(argv[1]);
  L = stoi(argv[2]);
  H = stoi(argv[3]);
  require(q >= 2 && q <= 8 && (L == 2 || L == 4) && H > 0, "domain");
  N = 1;
  for (int i = 0; i < L; i++)
    N *= q;
  for (int i = 0; i < N; i++) {
    Word w(L);
    int n = i;
    for (int j = L; j-- > 0;) {
      w[j] = n % q;
      n /= q;
    }
    words.push_back(w);
  }
  generate();
  auto total = cases.size();
  input.open(argv[4], ios::binary);
  require(input.good(), "cannot open proof");
  while (!cases.empty()) {
    int b = get16();
    int z = get16();
    int m = get16();
    auto it = cases.find({b, z});
    require(it != cases.end(), "unknown or duplicate case");
    require(m == (int)it->second.size(), "size mismatch");
    vector<int> ids(m);
    for (int &i : ids)
      i = get16();
    auto sorted = ids;
    sort(sorted.begin(), sorted.end());
    require(sorted == it->second, "wrong candidate set");
    cases.erase(it);
    fill(pos, pos + N, -1);
    Edge threshold = type(0, b);
    linked.assign(m, vector<unsigned char>(m));
    for (int i = 0; i < m; i++) {
      pos[ids[i]] = i;
      for (int j = 0; j < i; j++)
        linked[i][j] = linked[j][i] = (type(ids[i], ids[j]) >= threshold);
    }
    int k = (1 << L) - 3;
    active[k].resize(m);
    iota(active[k].begin(), active[k].end(), 0);
    verify(k);
  }
  require(input.peek() == EOF && input.eof() && !input.bad(),
          "trailing data or read error");
  cout << "VERIFIED q=" << q << " L=" << L << " D=" << H << " cases=" << total
       << " nodes=" << nodes << " colored=" << colors << "\n";
} catch (exception const &e) {
  cerr << "REJECT " << e.what() << "\n";
  return 1;
}
