/* Entiers 64 bits sur cible 32 bits (operations decomposees ou appels de la bibliotheque de CompCert), conversions, comparaisons, builtins entiers. */
long long add64(long long a, long long b) { return a + b; }
long long sub64(long long a, long long b) { return a - b; }
long long mul64(long long a, long long b) { return a * b; }
long long div64(long long a, long long b) { return a / b; }
unsigned long long divu64(unsigned long long a, unsigned long long b) { return a / b; }
long long rem64(long long a, long long b) { return a % b; }
long long shl64(long long a, int n) { return a << n; }
long long shr64(long long a, int n) { return a >> n; }
unsigned long long shru64(unsigned long long a, int n) { return a >> n; }
long long and64(long long a, long long b) { return a & b; }
long long or64(long long a, long long b) { return a | b; }
long long xor64(long long a, long long b) { return a ^ b; }
long long neg64(long long a) { return -a; }
long long not64(long long a) { return ~a; }
int lt64(long long a, long long b) { return a < b; }
int ltu64(unsigned long long a, unsigned long long b) { return a < b; }
int eq64(long long a, long long b) { return a == b; }
long long ext64(int a) { return a; }
unsigned long long extu64(unsigned a) { return a; }
int trunc64(long long a) { return (int)a; }
long long const64(void) { return 0x123456789abcdefLL; }
long long load64(long long *p) { return *p; }
void store64(long long *p, long long v) { *p = v; }
int bswap(int x) { return __builtin_bswap(x); }
int clz(unsigned x) { return __builtin_clz(x); }
int ctz(unsigned x) { return __builtin_ctz(x); }
void memcpy_small(char *d, char *s) { __builtin_memcpy_aligned(d, s, 12, 4); }
void memcpy_big(char *d, char *s) { __builtin_memcpy_aligned(d, s, 200, 4); }
void fence(void) { __builtin_membar(); }
void fence_full(void) { __builtin_fence(); }
