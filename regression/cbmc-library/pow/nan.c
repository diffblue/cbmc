#include <math.h>

// The NaN results of pow, powf and powl for NaN arguments, which are those of glibc:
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

  CHECK("pow_qn_3", double, pow(qn, 3.0));
  CHECK("pow_qn_2", double, pow(qn, 2.0));
  CHECK("pow_qn_m3", double, pow(qn, -3.0));
  CHECK("pow_qn_half", double, pow(qn, 0.5));
  CHECK("pow_qn_inf", double, pow(qn, inf));
  CHECK("pow_qn_minf", double, pow(qn, -inf));
  CHECK("pow_2_qn", double, pow(two, qn));
  CHECK("pow_0_qn", double, pow(zero, qn));
  CHECK("pow_inf_qn", double, pow(inf, qn));
  CHECK("pow_minf_qn", double, pow(-inf, qn));
  CHECK("pow_m2_qn", double, pow(-two, qn));
  CHECK("powf_qn_3", float, powf(qnf, 3.0f));
  CHECK("powf_qn_2", float, powf(qnf, 2.0f));
  CHECK("powf_2_qn", float, powf(2.0f, qnf));
  CHECK("powl_qn_3", long double, powl(qnl, 3.0l));
  CHECK("powl_2_qn", long double, powl(2.0l, qnl));
  return 0;
}
