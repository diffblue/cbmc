// The padding bits of a nondeterministic or uninitialized object of type
// _BitInt(N) are nondeterministic; they are not part of its value (C23
// 6.2.6.2).

unsigned _BitInt(37) nondet_u37(void);
_BitInt(37) nondet_s37(void);

union U
{
  unsigned long long raw;
  unsigned _BitInt(37) u;
};

int main(void)
{
  unsigned _BitInt(37) n = nondet_u37();
  unsigned long long m = n;
  __CPROVER_assert(m == n, "m == n");
  __CPROVER_assert(n == m, "n == m");
  __CPROVER_assert(m < (1ULL << 37), "value in range");
  unsigned _BitInt(37) k = m;
  __CPROVER_assert(k == n, "same type, other padding");
  __CPROVER_assert((unsigned long long)n == m, "cast");

  unsigned _BitInt(37) uninit;
  unsigned long long mu = uninit;
  __CPROVER_assert(mu == uninit, "uninitialized");

  _BitInt(37) s = nondet_s37();
  long long l = s;
  __CPROVER_assert(l == s, "signed");
  __CPROVER_assert(s == (_BitInt(37))l, "signed, same type");
  __CPROVER_assert(l >= -(1LL << 36) && l < (1LL << 36), "signed in range");

  unsigned _BitInt(37) a[2];
  a[1] = a[0] + 0;
  __CPROVER_assert(a[0] == a[1], "array elements");

  union U un;
  un.u = n;
  __CPROVER_assert(un.raw == m, "padding bits may be set");
  return 0;
}
