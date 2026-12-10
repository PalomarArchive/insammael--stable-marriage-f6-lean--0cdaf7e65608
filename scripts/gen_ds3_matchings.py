#!/usr/bin/env python3
"""Generation helper (COMPUTATIONAL_CHECK only; the proof is done by Lean).
R = paper S8 matrix (1-based ranks). menRank i j = R_ij-1, womenRank j i = 6-R_ij (0-based).
Enumerates stable perms mu (man m -> woman mu[m]) and prints a Lean table."""
import itertools
R = [[1,3,5,2,4,6],[3,5,1,6,2,4],[5,1,3,4,6,2],[2,4,6,1,3,5],[6,2,4,3,5,1],[4,6,2,5,1,3]]
mr = [[R[i][j]-1 for j in range(6)] for i in range(6)]
wr = [[6-R[i][j] for i in range(6)] for j in range(6)]   # wr[j][i]
stable=[]
for p in itertools.permutations(range(6)):
    inv=[0]*6
    for m,w in enumerate(p): inv[w]=m
    if all(not(mr[m][w]<mr[m][p[m]] and wr[w][m]<wr[w][inv[w]]) for m in range(6) for w in range(6)):
        stable.append(p)
print(len(stable), "stable matchings")
if __name__=="__main__":
    import sys
    if len(sys.argv)>1 and sys.argv[1]=="lean":
        print(",\n".join("  ![" + ", ".join(map(str,p)) + "]" for p in stable))
