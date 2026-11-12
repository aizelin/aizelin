/* T8 : comparaisons signees et non signees (feuilles, entiers seulement). */
int sign(int x) { return (x > 0) - (x < 0); }
int maxu(unsigned a, unsigned b) { return a < b ? (int)b : (int)a; }
int clamp(int x, int lo, int hi) { if (x < lo) return lo; if (x >= hi) return hi; return x; }
int lt5(int x) { return x < 5; }
int ltu5(unsigned x) { return x < 5u; }
