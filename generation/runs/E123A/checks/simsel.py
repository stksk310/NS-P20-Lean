import json, itertools
L="axijk"
d=json.load(open(__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'../../E88/checks/global_certificate.json')))
def options(s):
    if len(s)==1: return [[[s[0]]]]
    if len(s)==2:
        y,z=s
        return [[[y,z]]] if (y==1 or z==1) else [[[y,z]],[[y],[z]]]
    if len(s)==3:
        y,z,w=s
        return [[[y,z,w]],[[y,z],[y,w]],[[y,z],[z,w]],[[y,w],[z,w]],[[y,z],[w]],[[y,w],[z]],[[z,w],[y]],[[y],[z],[w]]]
    return []
def isdp(f): return len(f)==2 and all(len(x)==1 for x in f)
def valid(sel):
    for r1 in range(10):
        for r2 in range(10):
            f1,f2=sel[r1],sel[r2]
            if r1==r2 or not isdp(f1) or not isdp(f2): continue
            l1={a for x in f1 for a in x}; l2={a for x in f2 for a in x}
            if not (l1&l2): continue
            if (r1<5)!=(r2<5) and r1%5!=r2%5 and l1==l2: continue
            return False
    return True
def canon(sel): return tuple(frozenset(tuple(sorted(x)) for x in f) for f in sel)
if __name__=="__main__":
  tot=0; bad=0
  for tab in sorted(d):
      rows=tab.split()
      supps=[sorted(L.index(c) for c in r) for r in rows]
      mine=set()
      for sel in itertools.product(*[options(s) for s in supps]):
          if valid(sel): mine.add(canon(sel))
      theirs=set()
      for plan in d[tab]:
          sel=[[sorted(L.index(c) for c in w) for w in fam.split('+')] for fam in plan.split()]
          theirs.add(canon(sel))
      tot+=len(theirs)
      if mine!=theirs:
          bad+=1
          if bad<4: print(tab, len(mine), len(theirs), list(mine-theirs)[:2], list(theirs-mine)[:2])
  print(tot,bad)
  