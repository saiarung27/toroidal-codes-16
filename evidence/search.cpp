#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
using U = uint64_t;
using P = array<int, 4>;
int q, l, n, D, K;
P p[4096];
int key[4096][4096];
int enc(P a) {
  int x = 0;
  for (int j = 0; j < l; j++)
    x = q * x + a[j];
  return x;
}
int typ(P a) {
  int s = 0;
  for (int &v : a) {
    v = min(v, q - v);
    s += v * v;
  }
  sort(a.rbegin(), a.rend());
  return s * 4096 + 4095 - enc(a);
}
struct Task {
  int b, z;
  vector<int> v;
};
vector<Task> jobs;
atomic<bool> found(false);
void anchor(int b) {
  int h = key[0][b];
  vector<pair<int, int>> g; // signed permutation index and translation
  vector<P> perms;
  P a = {0, 1, 2, 3};
  do {
    perms.push_back(a);
  } while (next_permutation(a.begin(), a.begin() + l));
  auto act = [&](int i, int t, int x) {
    P y = {};
    for (int j = 0; j < l; j++)
      y[j] =
          (p[t][j] + ((i >> j & 1) ? -1 : 1) * p[x][perms[i >> l][j]] + q) % q;
    return enc(y);
  };
  for (int i = 0; i < (int)perms.size() << l; i++)
    for (int t : {0, b})
      if (act(i, t, b) == b - t)
        g.emplace_back(i, t);
  using T = array<int, 3>;
  vector<pair<T, int>> all;
  for (int x = 0; x < n; x++)
    if (min(key[0][x], key[b][x]) >= h) {
      int m = x;
      for (auto [i, t] : g)
        m = min(m, act(i, t, x));
      all.push_back(
          {{min(key[0][x], key[b][x]), max(key[0][x], key[b][x]), m}, x});
    }
  sort(all.begin(), all.end());
  for (int i = 0; i < (int)all.size(); i++) {
    auto [w, z] = all[i];
    if (z != w[2])
      continue;
    Task J{b, z, {}};
    for (int j = i + 1; j < (int)all.size(); j++)
      if (key[z][all[j].second] >= h)
        J.v.push_back(all[j].second);
    jobs.push_back(move(J));
  }
}
template <int W> struct Solver {
  using S = array<U, W>;
  vector<S> e;
  vector<unsigned short> log;
  vector<int> v, path;
  long long nodes = 0;
  static inline int first(const S &a) {
    for (int i = 0; i < W; i++)
      if (a[i])
        return i * 64 + __builtin_ctzll(a[i]);
    return -1;
  }
  bool go(S a, int k) {
    ++nodes;
    if (k == 0)
      return true;
    S rest = a;
    for (int c = 1; c < k; c++) {
      S t = rest;
      int x = first(t);
      if (x < 0)
        break;
      do {
        rest[x / 64] ^= 1ULL << (x % 64);
        for (int i = 0; i < W; i++)
          t[i] &= ~e[x][i];
        x = first(t);
      } while (x >= 0);
    }
    for (int i = W - 1; i >= 0; --i)
      while (rest[i]) {
        int x = 64 * i + 63 - __builtin_clzll(rest[i]);
        U m = 1ULL << (x % 64);
        rest[i] ^= m;
        a[i] ^= m;
        log.push_back(v[x]);
        S b;
        for (int j = 0; j < W; j++)
          b[j] = a[j] & e[x][j];
        if (go(b, k - 1)) {
          path.push_back(v[x]);
          return true;
        }
      }
    log.push_back(0);
    return false;
  }
  void run(Task &J, int id, string name) {
    vector<pair<int, int>> d;
    int h = key[0][J.b];
    for (int i : J.v) {
      int c = 0;
      for (int j : J.v)
        c += key[i][j] >= h;
      d.push_back({-c, i});
    }
    sort(d.begin(), d.end());
    for (auto [_, i] : d)
      v.push_back(i);
    int m = v.size();
    assert(m <= 64 * W);
    e.resize(m);
    S a = {};
    for (int i = 0; i < m; i++) {
      a[i / 64] |= 1ULL << (i % 64);
      for (int j = 0; j < m; j++)
        if (i == j || key[v[i]][v[j]] >= h)
          e[i][j / 64] |= 1ULL << (j % 64);
    }
    bool ok = go(a, K - 3);
    if (ok && !found.exchange(true)) {
      cout << "YES";
      for (int i : {0, J.b, J.z}) {
        cout << " ";
        for (int j = 0; j < l; j++)
          cout << p[i][j];
      }
      for (int i : path) {
        cout << " ";
        for (int j = 0; j < l; j++)
          cout << p[i][j];
      }
      cout << endl;
    }
    if (!ok) {
      ofstream f(name + "/" + to_string(id), ios::binary);
      f.exceptions(ios::badbit | ios::failbit);
      auto put = [&](unsigned short a) { f.write((char *)&a, 2); };
      put(J.b);
      put(J.z);
      put(m);
      for (int i : v)
        put(i);
      f.write((char *)log.data(), 2 * log.size());
      f.close();
    }
#pragma omp critical
    {
      cerr << id << " " << J.b << " " << J.z << " " << m << " " << nodes << " "
           << omp_get_wtime() << endl;
    }
  }
  static inline double start;
};
int main(int argc, char **argv) {
  q = atoi(argv[1]);
  l = atoi(argv[2]);
  D = atoi(argv[3]);
  K = 1 << l;
  n = 1;
  for (int i = 0; i < l; i++)
    n *= q;
  for (int i = 0; i < n; i++) {
    int x = i;
    for (int j = l - 1; j >= 0; j--) {
      p[i][j] = x % q;
      x /= q;
    }
  }
  for (int i = 0; i < n; i++)
    for (int j = 0; j <= i; j++) {
      P a;
      for (int k = 0; k < 4; k++)
        a[k] = (p[i][k] - p[j][k] + q) % q;
      key[i][j] = key[j][i] = typ(a);
    }
  for (int b = 1; b < n; b++)
    if (key[0][b] / 4096 >= D && 4095 - key[0][b] % 4096 == enc(p[b]))
      anchor(b);
  sort(jobs.begin(), jobs.end(),
       [](auto &a, auto &b) { return a.v.size() > b.v.size(); });
  cerr << "tasks " << jobs.size() << endl;
  double begin = omp_get_wtime();
#pragma omp parallel for schedule(dynamic)
  for (int j = 0; j < (int)jobs.size(); j++)
    if (!found) {
      int m = jobs[j].v.size();
#define RUN(w)                                                                 \
  if (m <= 64 * w) {                                                           \
    Solver<w> s;                                                               \
    s.run(jobs[j], j, argv[4]);                                                \
  } else
      RUN(1)
      RUN(2) RUN(4) RUN(6) RUN(8) RUN(10) RUN(12) RUN(16) RUN(24) RUN(32)
          abort();
    }
  if (!found)
    cout << "NO " << jobs.size() << endl;
  cerr << "time " << omp_get_wtime() - begin << endl;
}
