/* SHA-512 (FIPS 180-4) sans libc, sur paires de mots de 32 bits (pas de long long : CompCert l'appellerait
   dans sa bibliotheque d'execution, absente ici). Verifieur d'empreinte epinglee : docs/secure-boot-cadrage.md §6. */
typedef unsigned u32;
typedef unsigned char u8;

#define VERDICT ((volatile u32 *) 0x3FF0u)   /* mot de verdict : VERDICT_OK ou VERDICT_BAD */
#define DESC    ((volatile u32 *) 0x3F00u)   /* DESC[0] = adresse de la charge, DESC[1] = longueur en octets */
#define DIGEST  ((volatile u32 *) 0x3F80u)   /* empreinte calculee (16 mots) : lue par le banc de test */
#define OUT_PORT ((volatile u32 *) 0x1001200cu)
#define VERDICT_OK  0x4F4B4F4Bu
#define VERDICT_BAD 0x00000000u

/* Empreinte epinglee (64 octets) : constante du segment R-X ; le banc de test la remplace (symbole `pinned`). */
const u8 pinned[64] = {
  0xdd,0xaf,0x35,0xa1,0x93,0x61,0x7a,0xba,0xcc,0x41,0x73,0x49,0xae,0x20,0x41,0x31,
  0x12,0xe6,0xfa,0x4e,0x89,0xa9,0x7e,0xa2,0x0a,0x9e,0xee,0xe6,0x4b,0x55,0xd3,0x9a,
  0x21,0x92,0x99,0x2a,0x27,0x4f,0xc1,0xa8,0x36,0xba,0x3c,0x23,0xa3,0xfe,0xeb,0xbd,
  0x45,0x4d,0x44,0x23,0x64,0x3c,0xe8,0x0e,0x2a,0x9a,0xc9,0x4f,0xa5,0x4c,0xa4,0x9f };

static const u32 K[160] = {
0x428a2f98,0xd728ae22, 0x71374491,0x23ef65cd, 0xb5c0fbcf,0xec4d3b2f, 0xe9b5dba5,0x8189dbbc,
0x3956c25b,0xf348b538, 0x59f111f1,0xb605d019, 0x923f82a4,0xaf194f9b, 0xab1c5ed5,0xda6d8118,
0xd807aa98,0xa3030242, 0x12835b01,0x45706fbe, 0x243185be,0x4ee4b28c, 0x550c7dc3,0xd5ffb4e2,
0x72be5d74,0xf27b896f, 0x80deb1fe,0x3b1696b1, 0x9bdc06a7,0x25c71235, 0xc19bf174,0xcf692694,
0xe49b69c1,0x9ef14ad2, 0xefbe4786,0x384f25e3, 0x0fc19dc6,0x8b8cd5b5, 0x240ca1cc,0x77ac9c65,
0x2de92c6f,0x592b0275, 0x4a7484aa,0x6ea6e483, 0x5cb0a9dc,0xbd41fbd4, 0x76f988da,0x831153b5,
0x983e5152,0xee66dfab, 0xa831c66d,0x2db43210, 0xb00327c8,0x98fb213f, 0xbf597fc7,0xbeef0ee4,
0xc6e00bf3,0x3da88fc2, 0xd5a79147,0x930aa725, 0x06ca6351,0xe003826f, 0x14292967,0x0a0e6e70,
0x27b70a85,0x46d22ffc, 0x2e1b2138,0x5c26c926, 0x4d2c6dfc,0x5ac42aed, 0x53380d13,0x9d95b3df,
0x650a7354,0x8baf63de, 0x766a0abb,0x3c77b2a8, 0x81c2c92e,0x47edaee6, 0x92722c85,0x1482353b,
0xa2bfe8a1,0x4cf10364, 0xa81a664b,0xbc423001, 0xc24b8b70,0xd0f89791, 0xc76c51a3,0x0654be30,
0xd192e819,0xd6ef5218, 0xd6990624,0x5565a910, 0xf40e3585,0x5771202a, 0x106aa070,0x32bbd1b8,
0x19a4c116,0xb8d2d0c8, 0x1e376c08,0x5141ab53, 0x2748774c,0xdf8eeb99, 0x34b0bcb5,0xe19b48a8,
0x391c0cb3,0xc5c95a63, 0x4ed8aa4a,0xe3418acb, 0x5b9cca4f,0x7763e373, 0x682e6ff3,0xd6b2b8a3,
0x748f82ee,0x5defb2fc, 0x78a5636f,0x43172f60, 0x84c87814,0xa1f0ab72, 0x8cc70208,0x1a6439ec,
0x90befffa,0x23631e28, 0xa4506ceb,0xde82bde9, 0xbef9a3f7,0xb2c67915, 0xc67178f2,0xe372532b,
0xca273ece,0xea26619c, 0xd186b8c7,0x21c0c207, 0xeada7dd6,0xcde0eb1e, 0xf57d4f7f,0xee6ed178,
0x06f067aa,0x72176fba, 0x0a637dc5,0xa2c898a6, 0x113f9804,0xbef90dae, 0x1b710b35,0x131c471b,
0x28db77f5,0x23047d84, 0x32caab7b,0x40c72493, 0x3c9ebe0a,0x15c9bebc, 0x431d67c4,0x9c100d4c,
0x4cc5d4be,0xcb3e42b6, 0x597f299c,0xfc657e2a, 0x5fcb6fab,0x3ad6faec, 0x6c44198c,0x4a475817 };

static const u32 H0[16] = {
0x6a09e667,0xf3bcc908, 0xbb67ae85,0x84caa73b, 0x3c6ef372,0xfe94f82b, 0xa54ff53a,0x5f1d36f1,
0x510e527f,0xade682d1, 0x9b05688c,0x2b3e6c1f, 0x1f83d9ab,0xfb41bd6b, 0x5be0cd19,0x137e2179 };

/* Mots haut (RH) et bas (RL) de ROTR64(n) d'un 64 bits (h, l), 0 < n < 32 ; pour n > 32, ROTR(n-32) avec mots echanges. */
#define RL(h,l,n) (((l) >> (n)) | ((h) << (32 - (n))))
#define RH(h,l,n) (((h) >> (n)) | ((l) << (32 - (n))))

static void compress(u32 *st, const u8 *p, u32 *w)
{
  u32 ah, al, bh, bl, ch, cl, dh, dl, eh, el, fh, fl, gh, gl, hh, hl;
  u32 i, t;
  for (i = 0; i < 32; i++)
    w[i] = ((u32) p[4*i] << 24) | ((u32) p[4*i+1] << 16) | ((u32) p[4*i+2] << 8) | p[4*i+3];
  for (i = 16; i < 80; i++) {
    u32 xh = w[2*(i-15)], xl = w[2*(i-15)+1];
    u32 yh = w[2*(i-2)],  yl = w[2*(i-2)+1];
    /* s0 = ROTR1 ^ ROTR8 ^ SHR7 ; s1 = ROTR19 ^ ROTR61 ^ SHR6 (61 = 32 + 29) */
    u32 s0h = RH(xh,xl,1) ^ RH(xh,xl,8) ^ (xh >> 7);
    u32 s0l = RL(xh,xl,1) ^ RL(xh,xl,8) ^ ((xl >> 7) | (xh << 25));
    u32 s1h = RH(yh,yl,19) ^ RL(yh,yl,29) ^ (yh >> 6);
    u32 s1l = RL(yh,yl,19) ^ RH(yh,yl,29) ^ ((yl >> 6) | (yh << 26));
    u32 lo, hi;
    lo = w[2*(i-16)+1] + s0l; hi = w[2*(i-16)] + s0h + (lo < s0l);
    t = w[2*(i-7)+1]; lo += t; hi += w[2*(i-7)] + (lo < t);
    lo += s1l; hi += s1h + (lo < s1l);
    w[2*i] = hi; w[2*i+1] = lo;
  }
  ah = st[0]; al = st[1]; bh = st[2]; bl = st[3]; ch = st[4]; cl = st[5]; dh = st[6]; dl = st[7];
  eh = st[8]; el = st[9]; fh = st[10]; fl = st[11]; gh = st[12]; gl = st[13]; hh = st[14]; hl = st[15];
  for (i = 0; i < 80; i++) {
    /* S1 = ROTR14 ^ ROTR18 ^ ROTR41 (41 = 32 + 9) */
    u32 S1h = RH(eh,el,14) ^ RH(eh,el,18) ^ RL(eh,el,9);
    u32 S1l = RL(eh,el,14) ^ RL(eh,el,18) ^ RH(eh,el,9);
    u32 chh = (eh & fh) ^ (~eh & gh), chl = (el & fl) ^ (~el & gl);
    u32 t1l, t1h, t2l, t2h, kl = K[2*i+1];
    t1l = hl + S1l;            t1h = hh + S1h + (t1l < S1l);
    t1l += chl;                t1h += chh + (t1l < chl);
    t1l += kl;                 t1h += K[2*i] + (t1l < kl);
    t = w[2*i+1];  t1l += t;   t1h += w[2*i] + (t1l < t);
    {
      /* S0 = ROTR28 ^ ROTR34 ^ ROTR39 (34 = 32 + 2, 39 = 32 + 7) */
      u32 S0h = RH(ah,al,28) ^ RL(ah,al,2) ^ RL(ah,al,7);
      u32 S0l = RL(ah,al,28) ^ RH(ah,al,2) ^ RH(ah,al,7);
      u32 mjh = (ah & bh) ^ (ah & ch) ^ (bh & ch), mjl = (al & bl) ^ (al & cl) ^ (bl & cl);
      t2l = S0l + mjl; t2h = S0h + mjh + (t2l < mjl);
    }
    hh = gh; hl = gl; gh = fh; gl = fl; fh = eh; fl = el;
    el = dl + t1l; eh = dh + t1h + (el < t1l);
    dh = ch; dl = cl; ch = bh; cl = bl; bh = ah; bl = al;
    al = t1l + t2l; ah = t1h + t2h + (al < t1l);
  }
  {
    u32 v[16];
    v[0]=ah; v[1]=al; v[2]=bh; v[3]=bl; v[4]=ch; v[5]=cl; v[6]=dh; v[7]=dl;
    v[8]=eh; v[9]=el; v[10]=fh; v[11]=fl; v[12]=gh; v[13]=gl; v[14]=hh; v[15]=hl;
    for (i = 0; i < 16; i += 2) {
      u32 lo = st[i+1] + v[i+1];
      st[i] += v[i] + (lo < v[i+1]); st[i+1] = lo;
    }
  }
}

/* Empreinte de n octets (n < 2^29) a p ; resultat : 16 mots (hi, lo, ...) dans st ; w : 160 mots de travail. */
static void sha512(const u8 *p, u32 n, u32 *st, u32 *w)
{
  u8 buf[256];
  u32 i, r = n & 127, full = n - r, tot, bits = n << 3;
  for (i = 0; i < 16; i++) st[i] = H0[i];
  for (i = 0; i < full; i += 128) compress(st, p + i, w);
  for (i = 0; i < r; i++) buf[i] = p[full + i];
  buf[r] = 0x80;
  tot = (r < 112) ? 128 : 256;
  for (i = r + 1; i < tot; i++) buf[i] = 0;
  buf[tot-5] = (u8) (n >> 29);
  buf[tot-4] = (u8) (bits >> 24); buf[tot-3] = (u8) (bits >> 16); buf[tot-2] = (u8) (bits >> 8); buf[tot-1] = (u8) bits;
  for (i = 0; i < tot; i += 128) compress(st, buf + i, w);
}

int main(void)
{
  u32 st[16], w[160], i, diff = 0;
  sha512((const u8 *) DESC[0], DESC[1], st, w);
  for (i = 0; i < 16; i++) {
    u32 e = ((u32) pinned[4*i] << 24) | ((u32) pinned[4*i+1] << 16) | ((u32) pinned[4*i+2] << 8) | pinned[4*i+3];
    DIGEST[i] = st[i];
    diff |= st[i] ^ e;
  }
  *VERDICT = (diff == 0) ? VERDICT_OK : VERDICT_BAD;
  *OUT_PORT = (u32) ((diff == 0) ? 'Y' : 'N') << 16;
#ifdef GATE
  /* Porte : la charge n'est atteinte que par ce saut, garde par diff == 0 ; sinon arret. */
  if (diff == 0) ((void (*)(void)) DESC[0])();
  for (;;) ;
#endif
  return 0;
}
