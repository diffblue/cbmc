#include <math.h>

// The NaN results of __builtin_powi, __builtin_powif and __builtin_powil for NaN arguments, which are those of glibc:
// the sign (and whether the NaN is quiet) of the result. Compiled with
// -DNATIVE, this program prints the results of the machine it runs on.

#ifdef NATIVE
#  include <stdio.h>
#  include <string.h>
#  define CHECK(name, type, r)                                                 \
    do                                                                         \
    {                                                                          \
      type r_ = (r);                                                           \
      unsigned char b_[sizeof(type)];                                          \
      memcpy(b_, &r_, sizeof(type));                                           \
      printf(                                                                  \
        "%s %s %s\n",                                                          \
        name,                                                                  \
        isnan(r_) ? (signbit(r_) ? "negative" : "positive") : "number",        \
        quiet_bit(b_, sizeof(type)) ? "quiet" : "signalling");                 \
    } while(0)
// the most significant fraction bit, for little-endian IEEE formats
static int quiet_bit(const unsigned char *b, size_t size)
{
  return size == 4   ? (b[2] & 0x40) != 0
         : size == 8 ? (b[6] & 0x08) != 0
                     : (b[13] & 0x80) != 0;
}
#  define OPERAND volatile
#  define CHECK_QUIET CHECK
#else
#  define CHECK(name, type, r)                                                 \
    do                                                                         \
    {                                                                          \
      type r_ = (r);                                                           \
      __CPROVER_assert(isnan(r_), name " is a NaN");                           \
      __CPROVER_assert(signbit(r_), name " is negative");                      \
      __CPROVER_assert(!signbit(r_), name " is positive");                     \
    } while(0)
#  define OPERAND
double __builtin_powi(double, int);
float __builtin_powif(float, int);
long double __builtin_powil(long double, int);
// whether a NaN is quiet: its most significant fraction bit is set
static int quietf(float f)
{
  union
  {
    float f;
    unsigned int i;
  } u = {f};
  return (u.i & 0x00400000u) != 0;
}
static int quietd(double d)
{
  union
  {
    double d;
    unsigned long long i;
  } u = {d};
  return (u.i & 0x0008000000000000ull) != 0;
}
#  define CHECK_QUIET(name, type, r)                                           \
    do                                                                         \
    {                                                                          \
      type rq_ = (r);                                                          \
      CHECK(name, type, rq_);                                                  \
      __CPROVER_assert(                                                        \
        sizeof(type) == sizeof(float) ? quietf(rq_) : quietd(rq_),             \
        name " is quiet");                                                     \
    } while(0)
#endif

int main(void)
{
  // negative quiet and signalling NaNs, and a positive quiet NaN
  union
  {
    unsigned int i;
    float f;
  } uqnf = {0xFFC00001u}, usnf = {0xFF800002u}, uqpf = {0x7FC00003u};
  union
  {
    unsigned long long i;
    double d;
  } uqn = {0xFFF8000000000001ull}, usn = {0xFFF0000000000002ull},
    uqp = {0x7FF8000000000003ull};
  // a binary128 long double (little-endian), as on arm64 and riscv64
  union
  {
    unsigned long long i[2];
    long double ld;
  } uqnl = {{1ull, 0xFFFF800000000000ull}};
  OPERAND float qnf = uqnf.f, snf = usnf.f, qpf = uqpf.f;
  OPERAND double qn = uqn.d, sn = usn.d, qp = uqp.d;
  OPERAND long double qnl = uqnl.ld;
  OPERAND double two = 2.0, zero = 0.0, inf = INFINITY;
  (void)qnf;
  (void)snf;
  (void)qpf;
  (void)qn;
  (void)sn;
  (void)qp;
  (void)qnl;
  (void)two;
  (void)zero;
  (void)inf;

  CHECK("powi_qn_1", double, __builtin_powi(qn, 1));
  CHECK_QUIET("powi_sn_1", double, __builtin_powi(sn, 1));
  CHECK("powi_qn_2", double, __builtin_powi(qn, 2));
  CHECK_QUIET("powi_sn_2", double, __builtin_powi(sn, 2));
  CHECK("powi_qn_m1", double, __builtin_powi(qn, -1));
  CHECK("powif_qn_3", float, __builtin_powif(qnf, 3));
  CHECK_QUIET("powif_sn_1", float, __builtin_powif(snf, 1));
  CHECK("powil_qn_2", long double, __builtin_powil(qnl, 2));
  return 0;
}
