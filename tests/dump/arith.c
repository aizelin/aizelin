/* Arithmetique entiere 32 bits : toutes les operations, immediats petits et grands. */
int add(int a, int b) { return a + b; }
int sub(int a, int b) { return a - b; }
int addi_small(int a) { return a + 7; }
int addi_big(int a) { return a + 100000; }
int const_big(void) { return 0x12345678; }
int const_neg(void) { return -2048; }
int mul(int a, int b) { return a * b; }
int mul_const(int a) { return a * 1000; }
int divs(int a, int b) { return a / b; }
unsigned divu(unsigned a, unsigned b) { return a / b; }
int rems(int a, int b) { return a % b; }
unsigned remu(unsigned a, unsigned b) { return a % b; }
int divs_const(int a) { return a / 10; }
unsigned divu_const(unsigned a) { return a / 10u; }
int and_(int a, int b) { return a & b; }
int or_(int a, int b) { return a | b; }
int xor_(int a, int b) { return a ^ b; }
int and_i(int a) { return a & 0xff; }
int or_i(int a) { return a | 0x7f0; }
int xor_i(int a) { return a ^ 0x55; }
int not_(int a) { return ~a; }
int neg(int a) { return -a; }
int shl(int a, int b) { return a << b; }
int shr(int a, int b) { return a >> b; }
unsigned shru(unsigned a, unsigned b) { return a >> b; }
int shl_i(int a) { return a << 5; }
int shr_i(int a) { return a >> 5; }
unsigned shru_i(unsigned a) { return a >> 5; }
int lt(int a, int b) { return a < b; }
int ltu(unsigned a, unsigned b) { return a < b; }
int le(int a, int b) { return a <= b; }
int leu(unsigned a, unsigned b) { return a <= b; }
int gt(int a, int b) { return a > b; }
int ge(int a, int b) { return a >= b; }
int eq(int a, int b) { return a == b; }
int ne(int a, int b) { return a != b; }
int eq0(int a) { return a == 0; }
int ne0(int a) { return a != 0; }
int lt_i(int a) { return a < 100; }
int ltu_i(unsigned a) { return a < 100u; }
int mulhi(int a, int b) { return (int)(((long long)a * b) >> 32); }
unsigned mulhiu(unsigned a, unsigned b) { return (unsigned)(((unsigned long long)a * b) >> 32); }
int sel(int c, int a, int b) { return c ? a : b; }
int absv(int a) { return a < 0 ? -a : a; }
int minv(int a, int b) { return a < b ? a : b; }
int sext8(int a) { return (signed char)a; }
int sext16(int a) { return (short)a; }
unsigned zext8(unsigned a) { return (unsigned char)a; }
unsigned zext16(unsigned a) { return (unsigned short)a; }
