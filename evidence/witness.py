from itertools import combinations
from collections import Counter
codes={7:"0000 2220 4363 3034 6623 1564 5450 2423 5232 0255 3002 4166 3516 2641 6316 1361",
8:"0000 4111 5375 1264 4434 0655 4766 0323 6461 2350 1417 3025 7714 5052 1741 5520"}
def test(q,s,l):
 w=[tuple(map(int,a)) for a in s.split()]
 assert len(w)==len(set(w))==2**l and all(len(a)==l and max(a)<q for a in w)
 h=Counter(sum(min(abs(i-j),q-abs(i-j))**2 for i,j in zip(a,b)) for a,b in combinations(w,2))
 print(q,l,min(h),sum(h.values()),sorted(h.items()))
 return min(h)
if __name__=='__main__':
 for q,s in codes.items():
  d=test(q,s,4)
  if d!={7:12,8:19}[q]:raise ValueError("wrong minimum")
