#!/usr/bin/env python3
"""COMPUTATIONAL_CHECK (not a Lean proof): the join-irreducible poset of the DS_3 stable-matching lattice
satisfies H6, HSHARE and HEXEC of Challenge theorem 2, and has 48 antichains (empty one included).
Independent of check_equality_case.py. Input: matrix R of paper S8 (1-based ranks)."""
import itertools
R = [[1,3,5,2,4,6],[3,5,1,6,2,4],[5,1,3,4,6,2],[2,4,6,1,3,5],[6,2,4,3,5,1],[4,6,2,5,1,3]]
n=6
wr=lambda w,m: 7-R[m][w]           # women's rank of man m (1-based)
stab=[]
for p in itertools.permutations(range(n)):
    inv=[0]*n
    for m,w in enumerate(p): inv[w]=m
    if all(not(R[m][w]<R[m][p[m]] and wr(w,m)<wr(w,inv[w])) for m in range(n) for w in range(n)): stab.append(p)
assert len(stab)==48
le=lambda p,q: all(R[i][p[i]]<=R[i][q[i]] for i in range(n))   # lattice order (man-optimal = bottom)
lt=lambda p,q: p!=q and le(p,q)
def lower_covers(q):
    below=[p for p in stab if lt(p,q)]
    return [p for p in below if not any(lt(p,r) and lt(r,q) for r in below)]
J=[q for q in stab if len(lower_covers(q))==1]
assert len(J)==15, len(J)
supp={q:frozenset(i for i in range(n) if q[i]!=lower_covers(q)[0][i]) for q in J}
assert all(len(s)==2 for s in supp.values())                     # all supports have size 2
idx={q:k for k,q in enumerate(J)}
# poset on J: rotation order = lattice order restricted to join-irreducibles
leJ=[[le(a,b) for b in J] for a in J]
# H6: six men; HSHARE: intersecting supports => comparable
assert all(leJ[a][b] or leJ[b][a] for a in range(15) for b in range(15) if supp[J[a]]&supp[J[b]])
# antichains
anti=0
for mask in range(1<<15):
    el=[k for k in range(15) if mask>>k&1]
    if all(not(leJ[a][b] and a!=b) and not(leJ[b][a] and a!=b) for a in el for b in el): anti+=1
assert anti==48, anti
# HEXEC: matching of a downset X = lattice join (each man takes the worse partner); stable matching m <-> X(m)={q in J: q<=m}
X_of={m:frozenset(idx[q] for q in J if le(q,m)) for m in stab}
m_of={X:m for m,X in X_of.items()}
assert len(m_of)==48
convex=0
for mask in range(1<<15):
    Q=[k for k in range(15) if mask>>k&1]
    S=set(Q)
    if any(leJ[x][z] and leJ[x][y] and leJ[y][z] and y not in S for x in Q for z in Q for y in range(15)): continue
    convex+=1
    D=set(k for k in range(15) if k not in S and any(leJ[k][z] for z in Q))      # strictly below Q, outside Q
    # linear extension of Q (sort by number of elements below it in J)
    e=sorted(Q,key=lambda k:sum(leJ[j][k] for j in range(15)))
    cur=set(D); state=m_of[frozenset(cur)]
    for k in e:
        cur.add(k); nxt=m_of[frozenset(cur)]            # X must be a downset: m_of lookup would KeyError otherwise
        part={i for i in range(n) if state[i]!=nxt[i]}
        assert part==set(supp[J[k]]) and len(part)>=2
        assert all(R[i][nxt[i]]>R[i][state[i]] for i in part)   # strict worsening
        state=nxt
print("OK: 48 stable matchings; 15 join-irreducibles; all supports of size 2; HSHARE holds;",anti,"antichains;",convex,"convex sets all executable (HEXEC)")
