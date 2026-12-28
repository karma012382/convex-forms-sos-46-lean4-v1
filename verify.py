"""Check finite polynomial identities for the plane map and the frame average.
All arrays are integer. Complex coefficients are represented by powers of i modulo four.
"""
from collections import Counter,defaultdict
from itertools import product
from math import comb,prod
from functools import lru_cache
from pathlib import Path
import sys,json,ast,hashlib
D=Path(__file__).resolve().parent
if not __debug__:raise SystemExit('Please run without optimization')
flip='--force-fail' in sys.argv
PINS={
    "lean/AxiomCheck.lean": "50e3b2e82f50d2cd025a6fe7d91e39a1377c0bbb5730d840ea2d56b2cb4bed53",
    "lean/ConvexSextic46/Avg.lean": "0bbd942c101148279ea97855f36e00e11fa8fdbf3bf231c2b384202aa12cd845",
    "lean/ConvexSextic46/Binary.lean": "41472c33aa63e3ca553075140a8f7a94bf6c52c2c0c597c004f46d0010fb1cdb",
    "lean/ConvexSextic46/Finite.lean": "c680484afe6160e014ec90ef8bdaef0e7e9d11424de2ec76386bbc72ffc2d5b5",
    "lean/ConvexSextic46/Gram.lean": "0b633b63d4ed586130502f09a7491109f0f100223046ea9035c285284d54ab68",
    "lean/ConvexSextic46/Plane.lean": "e911924577688e64a106e2305e728adc815ac95ad4052227605975f393264a3f",
    "lean/ConvexSextic46/Preliminaries.lean": "6c996a780d098df56a0332301918d457ebafdc81cf7636b6162c95599f4b6899",
    "lean/ConvexSextic46/Real.lean": "d2bb920314436a0f02b090e8a2d84adb74498962d7c334b353d1e300a53b3fc1",
    "lean/ConvexSextic46/SOS.lean": "26ff80227817603e0888a656ab68bc45d76310056531e22e3390fe64d76aac0a",
    "lean/ConvexSextic46.lean": "9ba5f5ce57b01ceb58e474afdb064dd0c827d370a5972952ddc69c895cff3274",
    "lean/lake-manifest.json": "829e511283e8e75c8e275d6c3d0b1bf819f8ca6582f6d0b9c4eab057ddd02db5",
    "lean/lakefile.toml": "75200c430017495fc27fedd86530a53bbba5f59753b4bcfc9493e3e9ece62dde",
    "lean/lean-toolchain": "ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c",
    "blocks.json": "c5611c65cba7fc752e74903ac32309908aca7e5234f0bd565e57f925b8c97e12"
}
tests=Counter()
bad=Counter()
def check(k,c):
    tests[k]+=1
    if not c:bad[k]+=1
def exps(n,d):
    if n==1:
        yield (d,)
        return
    for a in range(d+1):
        for b in exps(n-1,d-a):yield (a,)+b
def add(*m):return tuple(map(sum,zip(*m)))
def delta(i):return tuple(int(k==i) for k in range(4))
def odd(n):return prod(range(1,n,2))
Z=(0,0,0,0)
def sph_num(m):
    return 0 if any(e%2 for e in m) else prod(odd(e) for e in m)
def denom(n,d):return prod(range(n,n+d,2))
def nodes():
    for i in range(4):
        yield 64,delta(i)
        for j in range(i+1,4):
            for b in (1,-1):yield 8,add(delta(i),tuple(b*x for x in delta(j)))
    for tail in product((1,-1),repeat=3):yield 1,(1,)+tail
def ev(x,m):return prod(a**e for a,e in zip(x,m))
def get_gram():
    tables=json.loads((D.joinpath('blocks.json')).read_bytes())
    assert len(tables)==2
    rows=[]
    grams=[]
    for i,src in enumerate(tables):
        R=src['rows']
        n=[14,11][i]
        assert len(R)==len(src['gram'])==n
        h=[int(i==0 and j in [3,9,13]) for j in range(n)]
        M=[[173*a+4338*h[j]*h[k] for k,a in enumerate(row)] for j,row in enumerate(src['gram'])]
        if i==0 and flip:M[0][0]+=1
        for j in range(n):
            check('real_sym',all(M[j][k]==M[k][j] for k in range(n)))
        A=[r[:] for r in M]
        d=1
        for j in range(n):
            pivot=A[j][j]
            check('leading_minors',pivot>0)
            for k in range(j+1,n):
                for l in range(j+1,n):
                    v=A[k][l]*pivot-A[k][j]*A[j][l]
                    assert v%d==0
                    A[k][l]=v//d
            d=pivot
        rows.append(R)
        grams.append(M)
    return rows,grams

# z=x0+i x1; columns proportional to s^2,st,t^2 in exp(-2iθ),1,exp(2iθ).
# Each entry: (input slot, cubic monomial, phase, scalar).
def features(r):
    a,i,(b,c,e)=r
    assert b+c+e==3 and (e%2==1)==(i==2)
    four=[[(0,0,1),(1,1,1),(2,0,-1)],[(0,0,2),(2,0,2)],[(0,0,1),(1,3,1),(2,0,-1)]]
    for j in range(b+1):
        for k in range(c+1):
            for l in range(e//2+1):
                x=(b+c-j-k,j+k,2*l,2*(e//2-l))
                coef=comb(b,j)*comb(c,k)*comb(e//2,l)
                for t,u,m in four[a]:
                    for d in ([0,1] if i<2 else [2,3]):
                        ph=u+j-k+((-1 if i==0 else 1) if d==1 else 0)
                        yield 4*t+d,(add(x,delta(d)) if d>=2 else x),ph%4,coef*m*(2 if d>=2 else 1)
def make_blocks(rows,grams):
    B=defaultdict(Counter)
    sheets=[]
    for rs,G in zip(rows,grams):
        F=[list(features(r)) for r in rs]
        sheets.append(F)
        for j,R in enumerate(F):
            for k,S in enumerate(F):
                for a,x,p,v in R:
                    for b,y,q,w in S:
                        s=[1,0,-1,0][(q-p)%4]
                        if s:B[a,b][add(x,y)]+=s*v*w*G[j][k]
    return B,sheets

# Integer moment of e1^A e2^B on a random orthonormal pair (e1,e2) in R^4,
# with common denominator DEN; expand the conditional projection I-e1 e1^T.
DEN=denom(4,12)*denom(3,6)
@lru_cache(None)
def pair_moment(a,b):
    if sum(b)%2:return 0
    if any(k%2 for k in add(a,b)):return 0
    total=0
    for g in product(*(range(0,j+1,2) for j in b)):
        # g copies paired by the identity component, the others by -e1 e1^T
        r=sum(b)-sum(g)
        c=prod(comb(j,k)*odd(k) for j,k in zip(b,g))*odd(r)*(-1)**(r//2)
        ea=tuple(x+y-z for x,y,z in zip(a,b,g))
        div=denom(3,sum(b))*denom(4,sum(ea))
        assert DEN%div==0
        total+=c*sph_num(ea)*(DEN//div)
    return total
# For A=(u0²,2u0u1,u1²) ⊗ u, the output is 64 T((u·x)^6).
def rank_one(B):
    H=Counter()
    for (a,b),r in B.items():
        k,i=divmod(a,4)
        l,j=divmod(b,4)
        v=add(delta(i),delta(j),(4-k-l,k+l,0,0))
        for x,c in r.items():
            H[v,x]+=comb(2,k)*comb(2,l)*c
    return {key:v for key,v in H.items() if v}
def twirl(H):
    # x=e1, u=t e1+s e2. Index = power of s in the answer.
    out=[0]*7
    for (u,x),w in H.items():
        for v in product(*(range(e+1) for e in u)):
            a=tuple(i+j-k for i,j,k in zip(u,x,v))
            out[sum(v)]+=w*prod(comb(i,k) for i,k in zip(u,v))*pair_moment(a,v)
    return out

# Each entry is a coefficient followed by the exponents of U,Q,R,T,D.
# Read the five-variable response, without evaluating source code.
def kernel():
    text=D.joinpath('lean/ConvexSextic46/Plane.lean').read_text(encoding='utf8')
    line=text.split('def ker (U Q R T D : ℝ) : ℝ :=\n')[1].splitlines()[0].strip()[1:-1]
    terms=[]
    for term in line.split(' + '):
        c,*factors=term.split('*')
        p=[0]*5
        for f in factors:
            p['UQRTD'.index(f[0])]+=int(f[2:]) if len(f)>1 else 1
        terms.append((int(c.strip('()')),tuple(p)))
    assert len(terms)==21
    return terms

def binary():
    # Verify the interpolation of each quadratic coefficient vector from
    # its values at 0, 1, -1, then every product on the 12-dimensional basis.
    lagrange=((2,0,0),(0,1,-1),(-2,1,1))
    for d,e in product(range(3),repeat=2):
        check('binary_basis',sum(w*t**e for w,t in zip(lagrange[d],(0,1,-1)))==2*(d==e))
    # 24 times the coefficient map at nodes 0,1,-1,2,-2.
    rows=[[24,0,0,0,0],[0,16,-16,-2,2],[-30,16,16,-1,-1],
          [0,-4,4,2,-2],[6,-4,-4,1,1]]
    for a,b in product(range(3),repeat=2):
        for j,row in enumerate(rows):
            check('binary_product',sum(v*t**(a+b) for v,t in zip(row,[0,1,-1,2,-2]))==24*(j==a+b))
    # Polarization on all ordered pairs of coefficient coordinates.
    for i,j,k,l in product(range(4),repeat=4):
        check('polarization',((i==k)+(i==l))*((j==k)+(j==l))-(i==k)*(j==k)-(i==l)*(j==l)
              ==(i==k)*(j==l)+(i==l)*(j==k))

def expand_kernel(terms,H):
    # Recover the full (6,6) coefficient tensor independently from dot products.
    out=Counter()
    for c,exp in terms:
        poly={(Z,Z):c}
        for (u,x,start),n in zip([(2,0,0),(0,2,0),(1,1,0),(0,2,2),(1,1,2)],exp):
            for _ in range(n):
                q=Counter()
                for (a,b),v in poly.items():
                    for i in [start,start+1]:
                        q[add(a,tuple(u*t for t in delta(i))),add(b,tuple(x*t for t in delta(i)))]+=v
                poly=q
        out.update(poly)
    for u,x in product(exps(4,6),repeat=2):
        check('response',out[u,x]==H.get((u,x),0))

# Variables U,X,D,h. Gram entries of H_t(u,u), H_t(x,x), H_t(u,x).
gram={(0,0):[(1,(2,0,0,0))],(1,1):[(1,(0,2,0,0))],
      (0,1):[(2,(0,0,2,0)),(-1,(1,1,0,0)),(2,(0,0,0,2))],
      (0,2):[(1,(1,0,1,0))],(1,2):[(1,(0,1,1,0))],
      (2,2):[(1,(1,1,0,0)),(-1,(0,0,0,2))]}
@lru_cache(None)
def pairings(ids):
    if not ids:return {(0,0,0,0):1}
    out=Counter()
    for j in range(1,len(ids)):
        for c,m in gram[ids[0],ids[j]]:
            for p,w in pairings(ids[1:j]+ids[j+1:]).items():
                out[add(m,p)]+=c*w
    return out

def contract(terms):
    # Expand the five projected products. Average first over s, then over t.
    # The denominator 64 comes from the six half-projections.
    first=Counter()
    for c,exp in terms:
        for a in product(*(range(k+1) for k in exp)):
            n=sum(a)
            if n%2:continue
            ids=(0,)*a[0]+(1,)*(a[1]+a[3])+(2,)*(a[2]+a[4])
            v=30*c*prod(comb(i,j) for i,j in zip(exp,a))*(-1)**sum(a[:3])
            b=[i-j for i,j in zip(exp,a)]
            for m,w in pairings(ids).items():
                first[add(m,(b[0],b[1]+b[3],b[2]+b[4],0))]+=v*w*(105//denom(3,n))
    out=Counter()
    for (u,x,d,h),c in first.items():
        assert h%2==0
        for j in range(h//2+1):
            k=h//2-j
            out[u+k,x+k,d+2*j]+=c*(105//(h+1))*comb(h//2,j)*(-1)**j
    expected={(0,0,6):64*73131075,(2,2,2):-4*176566804,(3,3,0):176566804-5*784112}
    for m in set(out)|set(expected):
        check('full_average',out[m]==64*105**2*expected.get(m,0))
    check('radial',64*784112*120==3920560*1536)
    # Compare the two coefficients of the nonradial term after clearing 180.
    check('score_dot',720==4*180)
    check('score_radial',3*120==2*180)

def mul(p,q):
    a,b,c,d=p
    e,f,g,h=q
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def dot(p,q):return sum(a*b for a,b in zip(p,q))
def direct(terms):
    # Explicit 26 x 26 finite sum at a test pair. Store r+s/sqrt(n)
    # as the two integers r,s with a common denominator n^6.
    pts=[(p,[0,40,32,27][dot(p,p)],dot(p,p)) for p in product((-1,0,1),repeat=3) if any(p)]
    assert len(pts)==26 and sum(w for _,w,_ in pts)==840
    u,x=(2,-1,3,1),(1,0,-2,4)
    U,X,D0=dot(u,u),dot(x,x),dot(u,x)
    total=0
    for (s,w,i),(t,v,j) in product(pts,repeat=2):
        n=i*j
        def refl(y):return mul(mul((0,)+s,y),(0,)+t)
        a,b,c=dot(refl(u),u),dot(refl(x),x),dot(refl(u),x)
        check('involution',refl(refl(u))==tuple(n*k for k in u) and dot(refl(x),u)==c)
        for coeff,exp in terms:
            r,h=1,0
            for (g,l),k in zip([(U,-a),(X,-b),(D0,-c),(X,b),(D0,c)],exp):
                for _ in range(k):r,h=n*r*g+h*l,n*(r*l+h*g)
            # After six factors the rational part is r/n^6.
            # Antipodal terms cancel the radical parts.
            total+=30*w*v*coeff*r*(36//n)**6
    goal=64*73131075*D0**6-3920560*(U*X)**3-176566804*(U*X)**2*(4*D0**2-U*X)
    check('direct_average',total==36**6*840**2*64*goal)


def sphere26():
    # Symmetric projective S^2 pairs. Clear norm^d and check all even total degrees.
    reduced=[v for v in product((-1,0,1),repeat=3) if v!=(0,0,0) and next(i for i in v if i)==1]
    assert len(reduced)==13
    for k in range(4):
        for e in exps(3,2*k):
            scale=6**k
            s=0
            for v in reduced:
                d=sum(i*i for i in v)
                w=[0,40,32,27][d]+int(flip and v==(1,0,0))
                s+=2*w*ev(v,e)*(scale//(d**k))
            check('two_sphere',s*denom(3,2*k)==840*scale*sph_num(e))
def sources(folder):
    for p in folder.iterdir():
        if p.name=='.lake':continue
        if p.is_symlink():raise ValueError('unexpected link')
        if p.is_dir():yield from sources(p)
        elif p.suffix in ('.lean','.toml','.json') or p.name=='lean-toolchain':yield p

def checks():
    actual={p.relative_to(D).as_posix():hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sources(D.joinpath('lean'))}
    actual['blocks.json']=hashlib.sha256(D.joinpath('blocks.json').read_bytes()).hexdigest()
    for name in set(actual)|set(PINS):check('source_hash',actual.get(name)==PINS.get(name))
    sphere26()
    tree=ast.parse(Path(__file__).read_text(encoding='utf8'))
    check('ast',not any(isinstance(n,ast.Div) or (isinstance(n,ast.Constant) and type(n.value) in (float,complex)) for n in ast.walk(tree)))
    for m in exps(4,6):
        check('cubature',sum(w*ev(v,m) for w,v in nodes())==8*sph_num(m))
    for m in exps(4,6):
        mean=8*sph_num(m)
        for i,j in product(range(4),repeat=2):
            score=0
            if m[j]:
                dm=tuple(m[k]+(k==i)-(k==j) for k in range(4))
                score=m[j]*sum(w*ev(v,dm) for w,v in nodes())
            check('score',8*sph_num(add(m,delta(i),delta(j)))==score+mean*int(i==j))
    rows,grams=get_gram()
    B,_=make_blocks(rows,grams)
    for a,b in product(range(12),repeat=2):
        k,i=divmod(a,4)
        l,j=divmod(b,4)
        c=4*min(k+l,2)+i
        d=4*max(k+l-2,0)+j
        for e in exps(4,6):
            check('real_hankel',B[a,b][e]==B[c,d][e]==B[b,a][e])
    H=rank_one(B)
    binary()
    terms=kernel()
    expand_kernel(terms,H)
    contract(terms)
    direct(terms)
    actual=twirl(H)
    expect=[0]*7
    expect[0]=64*73131075
    for j in range(4):
        expect[2*j]-=5*784112*comb(3,j)
    for j in range(3):
        expect[2*j]-=176566804*3*comb(2,j)
        expect[2*j+2]+=176566804*comb(2,j)
    for j in range(7):check('twirl',30*actual[j]==expect[j]*DEN)
    check('scale',73131075==15*4875405==72346963+784112)
    check('degree2',73131075*9-481612871==176566804)
    print('Nonzero response coefficients:',len(H))
    for label,count in tests.items():print('%-20s %6d checks  %d failed'%(label,count,bad[label]))
    print('FloatOps=0 CHECKS=%d BAD=%d EXIT=%d'%(sum(tests.values()),sum(bad.values()),int(bool(bad))))
    return int(bool(bad))
if __name__=='__main__':
    try:
        sys.exit(checks())
    except (AssertionError,IndexError,KeyError,ValueError,TypeError,OSError) as e:
        print('BAD=1 EXIT=1',type(e).__name__,e)
        sys.exit(1)
