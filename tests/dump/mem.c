/* Acces memoire : toutes les largeurs, variables globales, tableaux, structures, piles larges. */
signed char gsc; unsigned char guc; short gss; unsigned short gus; int gi; unsigned gu;
int garr[64]; short gsarr[32]; char gcarr[100];
const int gconst[4] = {1, 2, 3, 4};
const char gmsg[] = "bonjour";
struct S { char c; short s; int i; int arr[4]; };
struct S gst;

int load_sc(signed char *p) { return *p; }
int load_uc(unsigned char *p) { return *p; }
int load_ss(short *p) { return *p; }
int load_us(unsigned short *p) { return *p; }
int load_i(int *p) { return *p; }
void store_c(char *p, int v) { *p = v; }
void store_s(short *p, int v) { *p = v; }
void store_i(int *p, int v) { *p = v; }
int load_off(int *p) { return p[3]; }
void store_off(int *p, int v) { p[5] = v; }
int load_negoff(int *p) { return p[-2]; }
int load_far(int *p) { return p[2000]; }
void store_far(int *p, int v) { p[3000] = v; }
int get_gi(void) { return gi; }
void set_gi(int v) { gi = v; }
int get_gsc(void) { return gsc; }
unsigned get_guc(void) { return guc; }
int get_gss(void) { return gss; }
unsigned get_gus(void) { return gus; }
void set_gsc(int v) { gsc = v; }
void set_gss(int v) { gss = v; }
int get_garr(int i) { return garr[i]; }
void set_garr(int i, int v) { garr[i] = v; }
int get_garr5(void) { return garr[5]; }
short get_gsarr(int i) { return gsarr[i]; }
char get_gcarr(int i) { return gcarr[i]; }
int get_gconst(int i) { return gconst[i]; }
char get_gmsg(int i) { return gmsg[i]; }
int st_i(void) { return gst.i; }
void st_set(int v) { gst.arr[2] = v; gst.s = v; gst.c = v; }
int st_ptr(struct S *p) { return p->arr[3] + p->s + p->c; }
int sum(int *a, int n) { int s = 0; for (int i = 0; i < n; i++) s += a[i]; return s; }
void fill(char *a, int n, int v) { for (int i = 0; i < n; i++) a[i] = v; }
int big_frame(int x) { volatile int buf[1000]; buf[7] = x; buf[999] = x + 1; return buf[7] + buf[999]; }
int small_frame(int x) { volatile int buf[3]; buf[1] = x; return buf[1]; }
int local_arr(int x) { int a[10]; for (int i = 0; i < 10; i++) a[i] = x + i; return a[3] + a[9]; }
void copy_struct(struct S *d, struct S *p) { *d = *p; }
void copy_arr(int *d, int *s) { for (int i = 0; i < 16; i++) d[i] = s[i]; }
int volat(volatile int *p) { return *p + *p; }
void volst(volatile int *p, int v) { *p = v; *p = v + 1; }
