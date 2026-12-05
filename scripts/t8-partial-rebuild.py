import os,re,subprocess,sys,time,shutil
H=os.path.expanduser('~'); BR='/mnt/d/aizelin/RISC-V-irq2/proofs/compcert-bridge'
R=H+'/t8irq-rocq'; OLD=H+'/t8h14-val/rocq'
if not os.path.exists(R): shutil.copytree(OLD,R)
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
    oldv=f'{OLD}/{n}.v'
    same=os.path.exists(oldv) and open(oldv,'rb').read()==open(f'{BR}/{n}.v','rb').read() and os.path.exists(f'{OLD}/{n}.vo')
    stale[n]= (not same) or kdep[n] or any(stale[d] for d in deps[n])
todo=[n for n in order if stale[n]]
print('total',len(order),'stale',len(todo),flush=True)
if '--list' in sys.argv: print(' '.join(todo)); sys.exit()
B=H+'/irq-work/deps/bedrock2'; CC=H+'/compcert-dump'
flags=['-Q',B+'/deps/coqutil/src/coqutil','coqutil','-Q',B+'/deps/riscv-coq/src/riscv','riscv','-Q',CC+'/lib','compcert.lib','-Q',CC+'/common','compcert.common','-Q',CC+'/riscV','compcert.riscV','-Q',CC+'/backend','compcert.backend','-Q',CC+'/flocq','Flocq','-Q',R,'t8',
 '-Q',B+'/processor/src/processor','processor','-Q',B+'/deps/kami/Kami','Kami','-Q',B+'/bedrock2/src/bedrock2','bedrock2','-Q',B+'/compiler/src/compiler','compiler','-Q',B+'/LiveVerif/src/LiveVerif','LiveVerif','-Q',H+'/irq-work-kb','""']
failed=set();res=[]
for n in todo:
    if any(d in failed for d in deps[n]): failed.add(n); res.append((n,'SKIP',0)); continue
    for ext in ('.vo','.glob'): 
        try: os.remove(f'{R}/{n}{ext}')
        except: pass
    shutil.copy(f'{BR}/{n}.v',f'{R}/{n}.v')
    t0=time.time()
    p=subprocess.run(['bash','-c','ulimit -c 0; ulimit -v 12000000; source %s/irq-work/env/versions.env; eval "$(opam env --switch=${OPAM_SWITCH})"; cd %s; rocq c %s %s.v > %s.log 2>&1'%(H,R,' '.join(flags),n,n)])
    ok=p.returncode==0 and os.path.exists(f'{R}/{n}.vo')
    dt=int(time.time()-t0)
    res.append((n,'ok' if ok else 'FAIL',dt)); print(n,'ok' if ok else 'FAIL',dt,flush=True)
    if not ok: failed.add(n)
print('RESUME ok',sum(1 for r in res if r[1]=='ok'),'fail',sum(1 for r in res if r[1]=='FAIL'),'skip',sum(1 for r in res if r[1]=='SKIP'))
