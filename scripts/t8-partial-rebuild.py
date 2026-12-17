import os,re,subprocess,sys,time,shutil
# Reconstruit la passerelle CompCert (proofs/compcert-bridge) module par module, dans l'ordre des dependances.
# Variables : T8DIR (dossier de travail, defaut ~/t8-rocq), T8_OLD (ancien dossier de travail dont on reprend les .vo
# inchanges, facultatif), B2 (racine bedrock2, defaut <depot>/deps/bedrock2), OUT (.vo du noyau a plat, defaut
# ~/kernel-build), CCDIR (CompCert, lu par rocq-paths.toml).
H=os.path.expanduser('~'); ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BR=ROOT+'/proofs/compcert-bridge'
R=os.environ.get('T8DIR',H+'/t8-rocq'); OLD=os.environ.get('T8_OLD','')
B2=os.environ.get('B2',ROOT+'/deps/bedrock2'); KBOUT=os.environ.get('OUT',H+'/kernel-build')
if not os.path.exists(R):
    if OLD and os.path.isdir(OLD): shutil.copytree(OLD,R)
    else: os.makedirs(R)
names=sorted(f[:-2] for f in os.listdir(BR) if f.endswith('.v') and f.startswith('T8') or f=='AbiCompCert.v' and False)
names=[n for n in names]
IMP=re.compile(r"Require\s+(?:Import|Export)?\s*((?:[^.]|\.(?=\S))*?)\.(?=\s|$)")
deps={};kdep={}
for n in names:
    t=open(f'{BR}/{n}.v',encoding='utf8').read()
    ws={w.replace('t8.','') for m in IMP.finditer(t) for w in m.group(1).split()}
    deps[n]=ws&set(names)-{n}
    kdep[n]=any(re.fullmatch(r'K[A-Za-z0-9]+',w) or w.split('.')[0] in ('processor','bedrock2','compiler','Kami','LiveVerif') for w in ws)
# topo
order=[];seen=set()
def vis(n):
    if n in seen: return
    seen.add(n)
    for d in sorted(deps[n]): vis(d)
    order.append(n)
for n in names: vis(n)
stale={}
for n in order:
    oldv=f'{R}/{n}.v'
    same=os.path.exists(oldv) and open(oldv,'rb').read()==open(f'{BR}/{n}.v','rb').read() and os.path.exists(f'{R}/{n}.vo')
    stale[n]= (not same) or kdep[n] or any(stale[d] for d in deps[n])
todo=[n for n in order if stale[n]]
print('total',len(order),'stale',len(todo),flush=True)
if '--list' in sys.argv: print(' '.join(todo)); sys.exit()
HERE=os.path.dirname(os.path.abspath(__file__))
flags=subprocess.run(['python3','-I',HERE+'/rocq-paths.py','t8',
 '-D','bedrock2='+B2,'-D','out='+KBOUT,'-D','t8dir='+R],
 capture_output=True,text=True,check=True).stdout.strip()
GUARD=HERE+'/rocq-guard.py'
failed=set();res=[]
for n in todo:
    if any(d in failed for d in deps[n]): failed.add(n); res.append((n,'SKIP',0)); continue
    for ext in ('.vo','.glob'): 
        try: os.remove(f'{R}/{n}{ext}')
        except: pass
    shutil.copy(f'{BR}/{n}.v',f'{R}/{n}.v')
    t0=time.time()
    p=subprocess.run(['bash','-c','ulimit -c 0; source %s/env/versions.env; eval "$(opam env --switch=${OPAM_SWITCH})"; cd %s; nice -n 10 python3 %s 12000000 rocq c %s %s.v > %s.log 2>&1'%(ROOT,R,GUARD,flags,n,n)])
    ok=p.returncode==0 and os.path.exists(f'{R}/{n}.vo')
    dt=int(time.time()-t0)
    res.append((n,'ok' if ok else 'FAIL',dt)); print(n,'ok' if ok else 'FAIL',dt,flush=True)
    if not ok: failed.add(n)
print('RESUME ok',sum(1 for r in res if r[1]=='ok'),'fail',sum(1 for r in res if r[1]=='FAIL'),'skip',sum(1 for r in res if r[1]=='SKIP'))
