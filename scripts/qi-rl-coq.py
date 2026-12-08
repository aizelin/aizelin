# Emet la table RL (Coq) pour KOutQI : ensemble atteignable depuis l'etat A (producteur 0x2000 : envoi), tour perdu compris.
import sys
sys.argv=['x']
src=open('scripts/qi-rl.py').read().split('seen={init}')[0]
exec(src)
from collections import deque
first=step(init,False)   # A -> B
seen={first};dq=deque([first])
while dq:
    s=dq.popleft()
    for lost in ([False,True] if s[0]==0 else [False]):
        t=step(s,lost)
        if t not in seen: seen.add(t);dq.append(t)
assert init not in seen
def q1s(q): return '['+'; '.join('true' if b else 'false' for b in q)+']'
def b(x): return 'true' if x else 'false'
rows=sorted(seen,key=lambda s:(s[0],str(s)))
print('(* %d etats *)'%len(rows))
print('Definition RL : list TT := [')
print(';\n'.join('  (%d%%nat, %s, 0x%X, %s, 0x%X, %s, %d%%nat, %s)'%(c,b(py),cp,b(hv),rp,b(rv),q0,q1s(q1)) for (c,py,cp,hv,rp,rv,q0,q1) in rows)+' ].')
