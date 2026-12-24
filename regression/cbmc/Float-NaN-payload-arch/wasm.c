#include <math.h>

// WebAssembly (--arch emscripten) gives a NaN result a nondeterministic sign
// and, unless the payloads of all NaN operands are canonical (only the most
// significant fraction bit is set), a nondeterministic payload with the most
// significant fraction bit set (an "arithmetic NaN"). The .desc files state
// which properties hold.

#define CANONICAL(name, r)                                                     \
  do                                                                           \
  {                                                                            \
    union                                                                      \
    {                                                                          \
      float f;                                                                 \
      unsigned int i;                                                          \
    } r_;                                                                      \
    r_.f = (r);                                                                \
    __CPROVER_assert((r_.i & 0x7FFFFFFFu) == 0x7FC00000u, name " canonical");  \
    __CPROVER_assert(r_.i >> 31, name " negative");                            \
    __CPROVER_assert(!(r_.i >> 31), name " positive");                         \
  } while(0)

#define ARITHMETIC(name, r, propagated)                                        \
  do                                                                           \
  {                                                                            \
    union                                                                      \
    {                                                                          \
      float f;                                                                 \
      unsigned int i;                                                          \
    } r_;                                                                      \
    r_.f = (r);                                                                \
    __CPROVER_assert((r_.i & 0x7FC00000u) == 0x7FC00000u, name " arithmetic"); \
    __CPROVER_assert((r_.i & 0x7FFFFFFFu) == 0x7FC00000u, name " canonical");  \
    __CPROVER_assert(                                                          \
      (r_.i & 0x7FFFFFFFu) == ((propagated) & 0x7FFFFFFFu),                    \
      name " propagated");                                                     \
    __CPROVER_assert(                                                          \
      (r_.i & 0x7FFFFFFFu) == 0x7FC00000u ||                                   \
        (r_.i & 0x7FFFFFFFu) == ((propagated) & 0x7FFFFFFFu),                  \
      name " canonical or propagated");                                        \
  } while(0)

#define ARITHMETIC64(name, r, propagated)                                      \
  do                                                                           \
  {                                                                            \
    union                                                                      \
    {                                                                          \
      double d;                                                                \
      unsigned long long i;                                                    \
    } r_;                                                                      \
    r_.d = (r);                                                                \
    __CPROVER_assert(                                                          \
      (r_.i & 0x7FF8000000000000ull) == 0x7FF8000000000000ull,                 \
      name " arithmetic");                                                     \
    __CPROVER_assert(                                                          \
      (r_.i & 0x7FFFFFFFFFFFFFFFull) == 0x7FF8000000000000ull,                 \
      name " canonical");                                                      \
    __CPROVER_assert(                                                          \
      (r_.i & 0x7FFFFFFFFFFFFFFFull) ==                                        \
        ((propagated) & 0x7FFFFFFFFFFFFFFFull),                                \
      name " propagated");                                                     \
    __CPROVER_assert(                                                          \
      (r_.i & 0x7FFFFFFFFFFFFFFFull) == 0x7FF8000000000000ull ||               \
        (r_.i & 0x7FFFFFFFFFFFFFFFull) ==                                      \
          ((propagated) & 0x7FFFFFFFFFFFFFFFull),                              \
      name " canonical or propagated");                                        \
  } while(0)

#ifdef NONDET
// The operands are nondeterministic, so that the solver encodings rather
// than the simplifier see the operations.
unsigned int nondet_unsigned_int(void);
#  define OPERAND32(name, bits)                                                \
    union                                                                      \
    {                                                                          \
      unsigned int i;                                                          \
      float f;                                                                 \
    } name;                                                                    \
    name.i = nondet_unsigned_int();                                            \
    __CPROVER_assume(name.i == (bits))
#else
#  define OPERAND32(name, bits)                                                \
    union                                                                      \
    {                                                                          \
      unsigned int i;                                                          \
      float f;                                                                 \
    } name = {(bits)}
#endif

int main(void)
{
  // canonical NaNs of either sign, a quiet NaN with a payload, and a
  // signalling NaN
  OPERAND32(ucp, 0x7FC00000u);
  OPERAND32(ucn, 0xFFC00000u);
  OPERAND32(uqn, 0xFFC00001u);
  OPERAND32(usp, 0x7F800003u);
  float cp = ucp.f, cn = ucn.f, qn = uqn.f, sp = usp.f;
  float one = 1.0f, zero = 0.0f;

  // all NaN operands are canonical, or there is none
  CANONICAL("cp_plus_1", cp + one);
  CANONICAL("cn_times_cp", cn * cp);
  CANONICAL("0_div_0", zero / zero);
  // double has its own canonical NaN
  union
  {
    double d;
    unsigned long long i;
  } wide;
  wide.d = (double)cn;
  __CPROVER_assert(
    (wide.i & 0x7FFFFFFFFFFFFFFFull) == 0x7FF8000000000000ull,
    "double_cn canonical");

  // a NaN operand is not canonical: any arithmetic NaN
  ARITHMETIC("qn_plus_1", qn + one, 0xFFC00001u);
  ARITHMETIC("sp_div_1", sp / one, 0x7FC00003u);
  ARITHMETIC("cp_minus_qn", cp - qn, 0xFFC00001u);
  ARITHMETIC("rint_sp", rintf(sp), 0x7FC00003u);
  ARITHMETIC64("double_qn", (double)qn, 0xFFF8000020000000ull);

  // the bit operations are exact
  union
  {
    float f;
    unsigned int i;
  } negated;
  negated.f = -qn;
  __CPROVER_assert(negated.i == 0x7FC00001u, "minus_qn exact");

  return 0;
}
