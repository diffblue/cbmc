#include <math.h>

// The results of pow, powf and powl for signalling NaN arguments and for two
// NaN arguments, which are those of glibc: pow(x, +-0) and pow(1, y) are 1
// also for a quiet NaN, but x + y for a signalling one; for two NaN
// arguments, they return x + y (sysdeps/ieee754/dbl-64/e_pow.c,
// flt-32/e_powf.c, ldbl-128/e_powl.c), which GCC compiles as y + x in pow
// for AArch64. The .desc files select the architecture with --arch and
// -DARCH_..., which selects the expected results in E(...) (in the order
// x86_64, arm64, sparc64, hppa). Compiled with -DNATIVE and -DARCH_..., this program
// prints the results of the machine it runs on and whether they are the
// expected ones.

#if defined(ARCH_X86_64)
#  define E(x86_64, arm64, sparc64, hppa) (x86_64)
#elif defined(ARCH_ARM64)
#  define E(x86_64, arm64, sparc64, hppa) (arm64)
#elif defined(ARCH_SPARC64)
#  define E(x86_64, arm64, sparc64, hppa) (sparc64)
#elif defined(ARCH_HPPA)
#  define E(x86_64, arm64, sparc64, hppa) (hppa)
#else
#  error "no architecture selected"
#endif

#ifdef NATIVE
#  include <stdio.h>
typedef unsigned __int128 bits128;
#  define REPORT(name, ok, bits)                                               \
    printf("%s %s %s\n", name, bits, (ok) ? "as expected" : "UNEXPECTED")
#  define OPERAND volatile
#else
typedef unsigned __CPROVER_bitvector[128] bits128;
#  define REPORT(name, ok, bits) __CPROVER_assert(ok, name)
#  define OPERAND
#endif

union u32
{
  float f;
  unsigned int i;
};
union u64
{
  double d;
  unsigned long long i;
};
// a long double of 64 bits (hppa, sh4, mips, or the OS) or 128 bits
union uld
{
  long double ld;
  unsigned long long i64;
  bits128 i128;
};

static float f_of(unsigned int i)
{
  union u32 u;
  u.i = i;
  return u.f;
}
static double d_of(unsigned long long i)
{
  union u64 u;
  u.i = i;
  return u.d;
}
// the long double with the bits d64 if it has 64 bits, and (hi, lo) if it
// has 128
static long double
ld_of(unsigned long long d64, unsigned long long hi, unsigned long long lo)
{
  union uld u;
  u.i128 = 0;
  if(sizeof(long double) == sizeof(double))
    u.i64 = d64;
  else
    u.i128 = ((bits128)hi << 64) | lo;
  return u.ld;
}

#ifdef NATIVE
static char buffer[64];
#  define HEX32(i) (sprintf(buffer, "%08x", (i)), buffer)
#  define HEX64(i) (sprintf(buffer, "%016llx", (i)), buffer)
#  define HEXLD(u)                                                             \
    (sizeof(long double) == sizeof(double)                                     \
       ? (sprintf(buffer, "%016llx", (u).i64), buffer)                         \
       : (sprintf(                                                             \
            buffer,                                                            \
            "%016llx%016llx",                                                  \
            (unsigned long long)((u).i128 >> 64),                              \
            (unsigned long long)(u).i128),                                     \
          buffer))
#else
#  define HEX32(i) ""
#  define HEX64(i) ""
#  define HEXLD(u) ""
#endif

#define CHECK32(name, r, expected)                                             \
  do                                                                           \
  {                                                                            \
    union u32 r_;                                                              \
    r_.f = (r);                                                                \
    REPORT(name, r_.i == (expected), HEX32(r_.i));                             \
  } while(0)
#define CHECK64(name, r, expected)                                             \
  do                                                                           \
  {                                                                            \
    union u64 r_;                                                              \
    r_.d = (r);                                                                \
    REPORT(name, r_.i == (expected), HEX64(r_.i));                             \
  } while(0)
#define CHECKLD(name, r, expected)                                             \
  do                                                                           \
  {                                                                            \
    union uld r_, e_;                                                          \
    r_.i128 = 0;                                                               \
    e_.i128 = 0;                                                               \
    r_.ld = (r);                                                               \
    e_.ld = (expected);                                                        \
    REPORT(                                                                    \
      name,                                                                    \
      sizeof(long double) == sizeof(double) ? r_.i64 == e_.i64                 \
                                            : r_.i128 == e_.i128,              \
      HEXLD(r_));                                                              \
  } while(0)

// q denotes a quiet and s a signalling NaN in the IEEE 754-2008 encoding,
// which are the other way round on HPPA; _Q denotes the result of quieting
// a signalling NaN
// a quiet NaN
#define F_QA 0x7FC00001u
#define D_QA 0x7FF8000000000001ull
#define L_QA                                                                   \
  ld_of(0x7FF8000000000001ull, 0x7FFF800000000000ull, 0x0000000000000001ull)
// a negative quiet NaN
#define F_QB 0xFFC00002u
#define D_QB 0xFFF8000000000002ull
#define L_QB                                                                   \
  ld_of(0xFFF8000000000002ull, 0xFFFF800000000000ull, 0x0000000000000002ull)
// a signalling NaN
#define F_SA 0x7F800003u
#define D_SA 0x7FF0000000000003ull
#define L_SA                                                                   \
  ld_of(0x7FF0000000000003ull, 0x7FFF000000000000ull, 0x0000000000000003ull)
// a negative signalling NaN
#define F_SB 0xFF800004u
#define D_SB 0xFFF0000000000004ull
#define L_SB                                                                   \
  ld_of(0xFFF0000000000004ull, 0xFFFF000000000000ull, 0x0000000000000004ull)
// 1
#define F_ONE 0x3F800000u
#define D_ONE 0x3FF0000000000000ull
#define L_ONE                                                                  \
  ld_of(0x3FF0000000000000ull, 0x3FFF000000000000ull, 0x0000000000000000ull)
// SA, quieted
#define F_SA_Q 0x7FC00003u
#define D_SA_Q 0x7FF8000000000003ull
#define L_SA_Q                                                                 \
  ld_of(0x7FF8000000000003ull, 0x7FFF800000000000ull, 0x0000000000000003ull)
// SB, quieted
#define F_SB_Q 0xFFC00004u
#define D_SB_Q 0xFFF8000000000004ull
#define L_SB_Q                                                                 \
  ld_of(0xFFF8000000000004ull, 0xFFFF800000000000ull, 0x0000000000000004ull)
// QA, which is signalling on HPPA, quieted there
#define F_QA_HPPA_Q 0x7FA00001u
#define D_QA_HPPA_Q 0x7FF4000000000001ull
#define L_QA_HPPA_Q                                                            \
  ld_of(0x7FF4000000000001ull, 0x7FFF400000000000ull, 0x0000000000000001ull)
// QB, which is signalling on HPPA, quieted there
#define F_QB_HPPA_Q 0xFFA00002u
#define D_QB_HPPA_Q 0xFFF4000000000002ull
#define L_QB_HPPA_Q                                                            \
  ld_of(0xFFF4000000000002ull, 0xFFFF400000000000ull, 0x0000000000000002ull)
// the canonical NaN, the default NaN of RISC-V
#define F_CANONICAL 0x7FC00000u
#define D_CANONICAL 0x7FF8000000000000ull
#define L_CANONICAL                                                            \
  ld_of(0x7FF8000000000000ull, 0x7FFF800000000000ull, 0x0000000000000000ull)

int main(void)
{
  OPERAND float fqa = f_of(F_QA), fqb = f_of(F_QB), fsa = f_of(F_SA),
                fsb = f_of(F_SB), fone = f_of(F_ONE), fzero = 0.0f,
                fmzero = -0.0f;
  OPERAND double dqa = d_of(D_QA), dqb = d_of(D_QB), dsa = d_of(D_SA),
                 dsb = d_of(D_SB), done = d_of(D_ONE), dzero = 0.0,
                 dmzero = -0.0;
  OPERAND long double lqa = L_QA, lqb = L_QB, lsa = L_SA, lsb = L_SB,
                      lone = L_ONE, lzero = 0.0l, lmzero = -0.0l;

  CHECK64("pow_sa_zero", pow(dsa, dzero), E(D_SA_Q, D_SA_Q, D_SA_Q, D_ONE));
  CHECK64("pow_sa_mzero", pow(dsa, dmzero), E(D_SA_Q, D_SA_Q, D_SA_Q, D_ONE));
  CHECK64("pow_one_sa", pow(done, dsa), E(D_SA_Q, D_SA_Q, D_SA_Q, D_ONE));
  CHECK64("pow_sb_zero", pow(dsb, dzero), E(D_SB_Q, D_SB_Q, D_SB_Q, D_ONE));
  CHECK64("pow_one_sb", pow(done, dsb), E(D_SB_Q, D_SB_Q, D_SB_Q, D_ONE));
  CHECK64("pow_qa_zero", pow(dqa, dzero), E(D_ONE, D_ONE, D_ONE, D_QA_HPPA_Q));
  CHECK64("pow_one_qa", pow(done, dqa), E(D_ONE, D_ONE, D_ONE, D_QA_HPPA_Q));
  CHECK64("pow_qa_qb", pow(dqa, dqb), E(D_QA, D_QB, D_QB, D_QA_HPPA_Q));
  CHECK64("pow_qb_qa", pow(dqb, dqa), E(D_QB, D_QA, D_QA, D_QB_HPPA_Q));
  CHECK64("pow_sa_sb", pow(dsa, dsb), E(D_SA_Q, D_SB_Q, D_SB_Q, D_SA));
  CHECK64("pow_sb_sa", pow(dsb, dsa), E(D_SB_Q, D_SA_Q, D_SA_Q, D_SB));
  CHECK64("pow_sa_qb", pow(dsa, dqb), E(D_SA_Q, D_SA_Q, D_SA_Q, D_QB_HPPA_Q));
  CHECK64("pow_qa_sb", pow(dqa, dsb), E(D_QA, D_SB_Q, D_SB_Q, D_QA_HPPA_Q));
  CHECK32("powf_sa_zero", powf(fsa, fzero), E(F_SA_Q, F_SA_Q, F_SA_Q, F_ONE));
  CHECK32("powf_one_sa", powf(fone, fsa), E(F_SA_Q, F_SA_Q, F_SA_Q, F_ONE));
  CHECK32(
    "powf_qa_zero", powf(fqa, fzero), E(F_ONE, F_ONE, F_ONE, F_QA_HPPA_Q));
  CHECK32("powf_qa_qb", powf(fqa, fqb), E(F_QA, F_QA, F_QB, F_QA_HPPA_Q));
  CHECK32("powf_sa_sb", powf(fsa, fsb), E(F_SA_Q, F_SA_Q, F_SB_Q, F_SA));
  CHECK32("powf_qa_sb", powf(fqa, fsb), E(F_QA, F_SB_Q, F_SB_Q, F_QA_HPPA_Q));
  CHECKLD("powl_sa_zero", powl(lsa, lzero), E(L_SA_Q, L_SA_Q, L_SA_Q, L_ONE));
  CHECKLD("powl_one_sa", powl(lone, lsa), E(L_SA_Q, L_SA_Q, L_SA_Q, L_ONE));
  CHECKLD(
    "powl_qa_zero", powl(lqa, lzero), E(L_ONE, L_ONE, L_ONE, L_QA_HPPA_Q));
  CHECKLD("powl_qa_qb", powl(lqa, lqb), E(L_QA, L_QA, L_QB, L_QA_HPPA_Q));
  CHECKLD("powl_sa_sb", powl(lsa, lsb), E(L_SA_Q, L_SA_Q, L_SB_Q, L_SA));
  CHECKLD("powl_qa_sb", powl(lqa, lsb), E(L_QA, L_SB_Q, L_SB_Q, L_QA_HPPA_Q));
  return 0;
}
