import numpy as np
rng=np.random.default_rng(1)
def build(M,l,w,e):
    n=len(l); P=[i for i in range(n) if l[i]>0]; N=[i for i in range(n) if l[i]<0]
    S=sum(l[i] for i in P); lam=np.abs(l)/S; k,m=len(P),len(N)
    f=np.zeros((n,n)); sP=np.zeros(n); sN=np.zeros(n)
    sP[P]=np.sqrt(lam[P]); sN[N]=np.sqrt(lam[N])
    th=np.sqrt((k-1)/(m-1))
    u0=np.array([np.eye(n)[i]/np.sqrt(lam[i])-(sP if i in P else sN) for i in range(n)])
    sc=np.array([1 if i in P else th for i in range(n)]); u=u0*sc[:,None]
    c=.5*sum((1-k*lam[i])*u0[i] for i in P)+.5*th*sum((1-m*lam[i])*u0[i] for i in N)
    U=u-c; R2=(U**2).sum(1); assert np.allclose(R2,R2[0]); R2=R2[0]
    assert np.allclose((l[:,None]*u).sum(0),0)
    t=(sP+sN)/np.sqrt(2)
    # A,B with l.A=c+, l.B=c-
    i0=0; cp=[l@M[:,j] for j in range(n) if w[j]>0]; cm=[l@M[:,j] for j in range(n) if w[j]<0]
    A=np.zeros(n);B=np.zeros(n);A[i0]=(cp or [0])[0]/l[i0];B[i0]=(cm or [0])[0]/l[i0]
    rho=(A+B)/2; xi=(B-A)/2
    pts=[(1+0*e)*U[i]+e*(rho[i]*U[i]/R2+xi[i]*t) for i in range(n)]; q=[]
    for j in range(n):
        y=-(M[:,j]-rho+w[j]*xi)     # = (u_i-c).h - sigma
        s=sum(lam[i]*y[i] for i in P); assert abs(s-sum(lam[i]*y[i] for i in N))<1e-9
        h=sum(lam[i]*y[i]*u0[i]/sc[i] for i in range(n))
        sig=-(s+c@h)
        q.append(w[j]*t+e*(h+w[j]*sig*t))
    X=np.array(pts+q); assert np.allclose(X@(sP-sN),0)
    D=np.array([[((a-b)**2).sum() for b in q] for a in pts])
    return (D-R2-1)/(2*e)
for n in (4,5,7):
    l=rng.normal(size=n); l[:2]=abs(l[:2]); l[2:4]=-abs(l[2:4]); l[0]-=l.sum() if l[0]-l.sum()>0 else 0
    if abs(l.sum())>1e-9: l[2]-=l.sum()
    assert abs(l.sum())<1e-9 and l[2]<0, l
    w=np.where(rng.random(n)<.5,1,-1); M=rng.normal(size=(n,n))
    for j in range(n): M[0,j]+=((2. if w[j]>0 else -1.)-l@M[:,j])/l[0]
    print(n,abs(build(M,l,w,1e-6)-M).max())
