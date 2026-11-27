# Programmes de mesure : N=48 répétitions d une instruction entre deux rangements-marqueurs (0x7000, 0x7004) ; voir docs/temps-constant-cadrage.md.
import sys, random
M=0xFFFFFFFF
def R(op,f3,f7,rd,a,b): return op|rd<<7|f3<<12|a<<15|b<<20|f7<<25
def I(op,f3,rd,a,imm): return op|rd<<7|f3<<12|a<<15|(imm&0xFFF)<<20
def S(f3,a,b,imm): return 0x23|(imm&31)<<7|f3<<12|a<<15|b<<20|((imm>>5)&0x7F)<<25
def B(f3,a,b,off):
    o=off&0x1FFF
    return 0x63|((o>>11)&1)<<7|((o>>1)&15)<<8|f3<<12|a<<15|b<<20|((o>>5)&63)<<25|((o>>12)&1)<<31
def LUI(rd,v): return 0x37|rd<<7|(v&0xFFFFF000)
def ADDI(rd,a,imm): return I(0x13,0,rd,a,imm)
def li(rd,v):
    v&=M; hi=(v+0x800)&0xFFFFF000; lo=(v-hi)&M
    lo=lo-(1<<32) if lo>=1<<31 else lo
    return [LUI(rd,hi),ADDI(rd,rd,lo)]
def JAL(rd,off):
    o=off&0x1FFFFF
    return 0x6F|rd<<7|((o>>12)&255)<<12|((o>>11)&1)<<20|((o>>1)&1023)<<21|((o>>20)&1)<<31
NOP=ADDI(0,0,0)
N=48
def mk(kind,A,Bv):
    p=[]
    p+=li(1,A)+li(2,Bv)+li(30,0x7000)+li(29,0x7100)
    if kind.startswith('ld:'): p+=li(28,int(kind[3:],0))
    p+=[S(2,29,1,0), S(2,29,2,4)]
    p+=[NOP]*8
    p+=[S(2,30,0,0)]                  # marqueur 0
    for i in range(N):
        rd=3+(i%20)
        if kind=='nop': p.append(NOP)
        elif kind.startswith('R:'):
            f3,f7=map(lambda s:int(s,0),kind[2:].split(','))
            p.append(R(0x33,f3,f7,rd,1,2))
        elif kind=='Rdep':   # chaîne dépendante add
            p.append(R(0x33,0,0,1,1,2))
        elif kind.startswith('D:'):  # chaîne dépendante M : x1 = x1 op x2
            f3=int(kind[2:]); p.append(R(0x33,f3,1,5,5,2) if i else R(0x33,f3,1,5,1,2))
        elif kind=='lw': p.append(I(0x03,2,rd,29,0))
        elif kind=='lwdep': p.append(I(0x03,2,5,29,0)); 
        elif kind=='lwlw': p.append(I(0x03,2,5,29,0)) if i%2==0 else p.append(I(0x03,2,6,29,4))
        elif kind=='sw': p.append(S(2,29,1,8))
        elif kind=='swlw': p.append(S(2,29,1,8) if i%2==0 else I(0x03,2,rd,29,8))
        elif kind=='beq': p+= [B(0,1,2,8),NOP]; 
        elif kind=='bne': p+= [B(1,1,2,8),NOP]
        elif kind=='blt': p+= [B(4,1,2,8),NOP]
        elif kind=='bltu': p+= [B(6,1,2,8),NOP]
        elif kind.startswith('ld:'): p.append(I(0x03,2,rd,28,0))
        elif kind=='wp': p+=[B(0,1,1,8),S(2,30,0,12)]
    p.append(S(2,30,0,4))             # marqueur 4
    p+=[NOP]*8
    p.append(S(2,30,0,8))
    p.append(JAL(0,0))
    return p
if __name__=='__main__':
    kind,A,Bv,out=sys.argv[1],int(sys.argv[2],0),int(sys.argv[3],0),sys.argv[4]
    prog=mk(kind,A,Bv)
    for k in range(4):
        with open(f"{out}/program{k}.hex","w") as f:
            for w in prog+[0]*0: f.write(f"{(w>>(8*k))&255:02x}\n")
