"""Pure integer enumeration of the width-five adjacent branch local normal form."""
from itertools import combinations, permutations, product

# central edge, two row neighbors, two column neighbors, then their second edges
ROWS=(0,0,0,1,2,3,4,1,2)
COLS=(0,1,2,0,0,1,2,3,4)
POINT_PAIRS=tuple(combinations(range(9),2))
ALL_ORDERS=tuple(permutations(range(5)))
X_CHOICES=(1,2,3,4,5)

def keeps_ties(colors, estimate, tied):
    return [r for r in ALL_ORDERS if all(
        (r[estimate[i]]<r[estimate[j]]) == (colors[i]<colors[j])
        for i,j in POINT_PAIRS if tied[i]==tied[j]
    )]

def lt2(a,b):
    return sum(x<y for x,y in zip(a,b))>=2

def chronological(points):
    n=len(points)
    scores=[0]*n
    for i,j in combinations(range(n),2):
        if lt2(points[i],points[j]):
            scores[j]+=1
        elif lt2(points[j],points[i]):
            scores[i]+=1
        else:
            return False
    return len(set(scores))==n

def valid_balls():
    for x in X_CHOICES:
        other=set(X_CHOICES)-{x}
        for left in combinations(sorted(other),2):
            right=tuple(sorted(other-set(left)))
            for s in product(right,right,left,left):
                colors=(x,*left,*right,*s)
                for a,b in product(keeps_ties(colors,ROWS,COLS),keeps_ties(colors,COLS,ROWS)):
                    points=tuple((c,a[i],b[j]) for c,i,j in zip(colors,ROWS,COLS))
                    if chronological(points):
                        yield colors,a,b,points

def extensions(points,axis,rank):
    points=tuple((x,2*y+2,2*z+2) for x,y,z in points)
    rank=2*rank+2
    out=[]
    for label,other in product(X_CHOICES,range(1,12)):
        q=(label,rank,other) if axis==1 else (label,other,rank)
        if q not in points and chronological((*points,q)):
            out.append((label,other))
    return out

def main():
    normal_forms=list(valid_balls())
    ext_profiles=[]
    assert len(normal_forms)==2,normal_forms
    for colors,ys,zs,points in normal_forms:
        assert colors[0]==3
        print('base',colors,ys,zs,points)
        for axis,series in ((1,ys),(2,zs)):
            for new in (3,4):
                out=extensions(points,axis,series[new])
                assert len(set(c for c,_ in out))==1
                print('extension',axis,series[new],out)
                ext_profiles.append(out)
    print('Verified exhaustive radius-one normal forms and outer extensions.')

if __name__=='__main__':main()
