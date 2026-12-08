# etat: (cur, py, cp, hv, rp, rv, q0n, q1) ; q1 tuple de bool (True = message reel)
# producteur: py False = prochain ecall = send ; True = yield
from collections import deque
init=(0,False,0x3000,False,0x1C00,False,0,())
def step(s,lost):
    cur,py,cp,hv,rp,rv,q0,q1=s
    nx=(cur+1)%3
    if cur==0:
        if lost: return (nx,py,cp,hv,rp,rv,q0,q1)
        if not py:
            assert q0==0,('send q0',s); return (nx,True,cp,hv,rp,rv,1,q1)
        return (nx,False,cp,hv,rp,rv,q0,q1)
    if cur==1:
        if cp in(0x3000,0x3078):
            if q1: return (nx,py,0x3068,q1[0],rp,rv,q0,q1[1:])
            return (nx,py,0x3068,False,rp,rv,q0,q1)
        return (nx,py,0x3078,False,rp,rv,q0,q1)
    # relais : 0x1C10 avec a1 reel = envoi (ecall 0x1C20) ; sinon (0x1C00, 0x1C24, ou 0x1C10 avec sentinelle) = recv (ecall 0x1C0C)
    if rp==0x1C10 and rv:
        assert q1==(),('send q1',s)
        return (nx,py,cp,hv,0x1C24,False,q0,(True,))
    if q0: return (nx,py,cp,hv,0x1C10,True,0,q1)
    return (nx,py,cp,hv,0x1C10,False,q0,q1)
seen={init};dq=deque([init])
while dq:
    s=dq.popleft()
    for lost in ([False,True] if s[0]==0 else [False]):
        t=step(s,lost)
        if t not in seen: seen.add(t);dq.append(t)
print(len(seen))
for s in sorted(seen,key=str): print(s)
