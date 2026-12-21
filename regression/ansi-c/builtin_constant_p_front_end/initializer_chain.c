// Clang evaluates the initializers of const-qualified objects.  Each of these
// names the previous object twice, so evaluating every reference anew would
// take time exponential in the length of the chain (2^39 evaluations of c0).
static const unsigned long long c0 = 1;
static const unsigned long long c1 = c0 + c0;
static const unsigned long long c2 = c1 + c1;
static const unsigned long long c3 = c2 + c2;
static const unsigned long long c4 = c3 + c3;
static const unsigned long long c5 = c4 + c4;
static const unsigned long long c6 = c5 + c5;
static const unsigned long long c7 = c6 + c6;
static const unsigned long long c8 = c7 + c7;
static const unsigned long long c9 = c8 + c8;
static const unsigned long long c10 = c9 + c9;
static const unsigned long long c11 = c10 + c10;
static const unsigned long long c12 = c11 + c11;
static const unsigned long long c13 = c12 + c12;
static const unsigned long long c14 = c13 + c13;
static const unsigned long long c15 = c14 + c14;
static const unsigned long long c16 = c15 + c15;
static const unsigned long long c17 = c16 + c16;
static const unsigned long long c18 = c17 + c17;
static const unsigned long long c19 = c18 + c18;
static const unsigned long long c20 = c19 + c19;
static const unsigned long long c21 = c20 + c20;
static const unsigned long long c22 = c21 + c21;
static const unsigned long long c23 = c22 + c22;
static const unsigned long long c24 = c23 + c23;
static const unsigned long long c25 = c24 + c24;
static const unsigned long long c26 = c25 + c25;
static const unsigned long long c27 = c26 + c26;
static const unsigned long long c28 = c27 + c27;
static const unsigned long long c29 = c28 + c28;
static const unsigned long long c30 = c29 + c29;
static const unsigned long long c31 = c30 + c30;
static const unsigned long long c32 = c31 + c31;
static const unsigned long long c33 = c32 + c32;
static const unsigned long long c34 = c33 + c33;
static const unsigned long long c35 = c34 + c34;
static const unsigned long long c36 = c35 + c35;
static const unsigned long long c37 = c36 + c36;
static const unsigned long long c38 = c37 + c37;
static const unsigned long long c39 = c38 + c38;

int main(void)
{
#ifdef __clang__
  _Static_assert(__builtin_constant_p(c39), "c39");
#else
  _Static_assert(!__builtin_constant_p(c39), "c39");
#endif
  return 0;
}
