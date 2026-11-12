/* Flot de controle : toutes les branches, boucles, switch (table et arbre), appels directs, indirects, terminaux. */
extern int ext1(int);
extern int ext2(int, int);
extern int ext9(int, int, int, int, int, int, int, int, int, int);
extern void vext(void);
int (*fptr)(int);

int br_eq(int a, int b) { if (a == b) return 1; return 0; }
int br_ne(int a, int b) { if (a != b) return 1; return 0; }
int br_lt(int a, int b) { if (a < b) return 1; return 0; }
int br_ltu(unsigned a, unsigned b) { if (a < b) return 1; return 0; }
int br_ge(int a, int b) { if (a >= b) return 1; return 0; }
int br_geu(unsigned a, unsigned b) { if (a >= b) return 1; return 0; }
int br_gt(int a, int b) { if (a > b) return 1; return 0; }
int br_le(int a, int b) { if (a <= b) return 1; return 0; }
int br_z(int a) { if (a) return 5; return 6; }
int br_i(int a) { if (a == 1234) return 5; if (a < 77) return 7; return 6; }
int loop_while(int n) { int s = 0; while (n > 0) { s += n; n--; } return s; }
int loop_for(int n) { int s = 0; for (int i = 0; i < n; i++) s += i * i; return s; }
int loop_do(int n) { int s = 0; do { s += n; n -= 3; } while (n > 0); return s; }
int loop_nested(int n) { int s = 0; for (int i = 0; i < n; i++) for (int j = 0; j < i; j++) s += i ^ j; return s; }
int loop_break(int n) { int s = 0; for (int i = 0; i < n; i++) { if (i == 17) break; if (i & 1) continue; s += i; } return s; }
int fact(int n) { return n <= 1 ? 1 : n * fact(n - 1); }
int fib(int n) { return n < 2 ? n : fib(n - 1) + fib(n - 2); }
int sw_dense(int x) { switch (x) { case 0: return 10; case 1: return 11; case 2: return 14; case 3: return 17; case 4: return 20; case 5: return 33; case 6: return 40; case 7: return 41; default: return -1; } }
int sw_sparse(int x) { switch (x) { case 3: return 1; case 300: return 2; case 9000: return 3; default: return 0; } }
int sw_fall(int x) { int r = 0; switch (x) { case 1: r += 1; case 2: r += 2; break; case 3: r += 4; default: r += 8; } return r; }
int call1(int a) { return ext1(a) + 1; }
int call2(int a, int b) { return ext2(a, b) + ext2(b, a); }
int call9(void) { return ext9(1, 2, 3, 4, 5, 6, 7, 8, 9, 10); }
int tail1(int a) { return ext1(a + 1); }
void tailv(void) { vext(); }
int callind(int a) { return fptr(a); }
int callind2(int (*f)(int), int a) { return f(a) + f(a + 1); }
int many_args(int a, int b, int c, int d, int e, int f, int g, int h, int i, int j) { return a + b * c - d + e * f + g - h + i * j; }
int keep_live(int a, int b) { int x = ext1(a); int y = ext1(b); return x + y + a + b; }
int andand(int a, int b, int c) { return a && b && c; }
int oror(int a, int b, int c) { return a || b || c; }
int ternary(int a, int b, int c) { return a ? (b ? 1 : 2) : (c ? 3 : 4); }
