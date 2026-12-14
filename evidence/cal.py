from witness import test
for l,A in [(4,[2,4,6,12]),(2,[4,5,9,10,17])]:
 for q,d in enumerate(A,3 if l==4 else 4):
  s=open(f'{q}-{l}-{d}.out').read().split()
  assert s[0]=='YES' and test(q,' '.join(s[1:]),l)==d
  assert open(f'{q}-{l}-{d+1}.out').read().startswith("NO ")
