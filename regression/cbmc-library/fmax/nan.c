#include <math.h>

// The results of fmax, fmin, fmaxf, fminf, fmaxl and fminl for NaN
// arguments, which are those of glibc: its generic implementation
// (math/s_fmax_template.c) ignores a quiet NaN argument and returns x + y
// if an argument is a signalling NaN; the implementations for x86-64
// (sysdeps/x86_64/fpu/s_fmax.S) and AArch64 (fmaxnm) give the same results,
// and those for RISC-V (sysdeps/riscv/rvd/s_fmax.c) the canonical NaN for
// two NaN arguments. The .desc files select the architecture with --arch
// and -DARCH_..., which selects the expected results in E(...) (in the order
// x86_64, arm64, riscv64, sparc64, hppa). Compiled with -DNATIVE and -DARCH_...,
// this program prints the results of the machine it runs on and whether
// they are the expected ones.

#if defined(ARCH_X86_64)
#  define E(x86_64, arm64, riscv64, sparc64, hppa) (x86_64)
#elif defined(ARCH_ARM64)
#  define E(x86_64, arm64, riscv64, sparc64, hppa) (arm64)
#elif defined(ARCH_RISCV64)
#  define E(x86_64, arm64, riscv64, sparc64, hppa) (riscv64)
#elif defined(ARCH_SPARC64)
#  define E(x86_64, arm64, riscv64, sparc64, hppa) (sparc64)
#elif defined(ARCH_HPPA)
#  define E(x86_64, arm64, riscv64, sparc64, hppa) (hppa)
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

  CHECK64(
    "fmax_qa_qb",
    fmax(dqa, dqb),
    E(D_QA, D_QA, D_CANONICAL, D_QA, D_QA_HPPA_Q));
  CHECK64(
    "fmax_qb_qa",
    fmax(dqb, dqa),
    E(D_QB, D_QB, D_CANONICAL, D_QB, D_QB_HPPA_Q));
  CHECK64(
    "fmax_sa_qb",
    fmax(dsa, dqb),
    E(D_SA_Q, D_SA_Q, D_CANONICAL, D_SA_Q, D_QB_HPPA_Q));
  CHECK64(
    "fmax_qb_sa",
    fmax(dqb, dsa),
    E(D_QB, D_SA_Q, D_CANONICAL, D_SA_Q, D_QB_HPPA_Q));
  CHECK64(
    "fmax_qa_sb",
    fmax(dqa, dsb),
    E(D_QA, D_SB_Q, D_CANONICAL, D_SB_Q, D_QA_HPPA_Q));
  CHECK64(
    "fmax_sa_sb", fmax(dsa, dsb), E(D_SA_Q, D_SA_Q, D_CANONICAL, D_SB_Q, D_SA));
  CHECK64(
    "fmax_sb_sa", fmax(dsb, dsa), E(D_SB_Q, D_SB_Q, D_CANONICAL, D_SA_Q, D_SB));
  CHECK64(
    "fmax_sa_one",
    fmax(dsa, done),
    E(D_SA_Q, D_SA_Q, D_CANONICAL, D_SA_Q, D_ONE));
  CHECK64(
    "fmax_one_sb",
    fmax(done, dsb),
    E(D_SB_Q, D_SB_Q, D_CANONICAL, D_SB_Q, D_ONE));
  CHECK64(
    "fmax_qa_one", fmax(dqa, done), E(D_ONE, D_ONE, D_ONE, D_ONE, D_QA_HPPA_Q));
  CHECK64(
    "fmax_one_qb", fmax(done, dqb), E(D_ONE, D_ONE, D_ONE, D_ONE, D_QB_HPPA_Q));
  CHECK64(
    "fmin_qa_qb",
    fmin(dqa, dqb),
    E(D_QA, D_QA, D_CANONICAL, D_QA, D_QA_HPPA_Q));
  CHECK64(
    "fmin_qb_qa",
    fmin(dqb, dqa),
    E(D_QB, D_QB, D_CANONICAL, D_QB, D_QB_HPPA_Q));
  CHECK64(
    "fmin_sa_qb",
    fmin(dsa, dqb),
    E(D_SA_Q, D_SA_Q, D_CANONICAL, D_SA_Q, D_QB_HPPA_Q));
  CHECK64(
    "fmin_qb_sa",
    fmin(dqb, dsa),
    E(D_QB, D_SA_Q, D_CANONICAL, D_SA_Q, D_QB_HPPA_Q));
  CHECK64(
    "fmin_qa_sb",
    fmin(dqa, dsb),
    E(D_QA, D_SB_Q, D_CANONICAL, D_SB_Q, D_QA_HPPA_Q));
  CHECK64(
    "fmin_sa_sb", fmin(dsa, dsb), E(D_SA_Q, D_SA_Q, D_CANONICAL, D_SB_Q, D_SA));
  CHECK64(
    "fmin_sb_sa", fmin(dsb, dsa), E(D_SB_Q, D_SB_Q, D_CANONICAL, D_SA_Q, D_SB));
  CHECK64(
    "fmin_sa_one",
    fmin(dsa, done),
    E(D_SA_Q, D_SA_Q, D_CANONICAL, D_SA_Q, D_ONE));
  CHECK64(
    "fmin_one_sb",
    fmin(done, dsb),
    E(D_SB_Q, D_SB_Q, D_CANONICAL, D_SB_Q, D_ONE));
  CHECK64(
    "fmin_qa_one", fmin(dqa, done), E(D_ONE, D_ONE, D_ONE, D_ONE, D_QA_HPPA_Q));
  CHECK64(
    "fmin_one_qb", fmin(done, dqb), E(D_ONE, D_ONE, D_ONE, D_ONE, D_QB_HPPA_Q));
  CHECK32(
    "fmaxf_qa_qb",
    fmaxf(fqa, fqb),
    E(F_QA, F_QA, F_CANONICAL, F_QA, F_QA_HPPA_Q));
  CHECK32(
    "fmaxf_sa_qb",
    fmaxf(fsa, fqb),
    E(F_SA_Q, F_SA_Q, F_CANONICAL, F_SA_Q, F_QB_HPPA_Q));
  CHECK32(
    "fmaxf_qa_sb",
    fmaxf(fqa, fsb),
    E(F_QA, F_SB_Q, F_CANONICAL, F_SB_Q, F_QA_HPPA_Q));
  CHECK32(
    "fmaxf_sb_sa",
    fmaxf(fsb, fsa),
    E(F_SB_Q, F_SB_Q, F_CANONICAL, F_SA_Q, F_SB));
  CHECK32(
    "fmaxf_sa_one",
    fmaxf(fsa, fone),
    E(F_SA_Q, F_SA_Q, F_CANONICAL, F_SA_Q, F_ONE));
  CHECK32(
    "fmaxf_qa_one",
    fmaxf(fqa, fone),
    E(F_ONE, F_ONE, F_ONE, F_ONE, F_QA_HPPA_Q));
  CHECK32(
    "fminf_qa_qb",
    fminf(fqa, fqb),
    E(F_QA, F_QA, F_CANONICAL, F_QA, F_QA_HPPA_Q));
  CHECK32(
    "fminf_sa_qb",
    fminf(fsa, fqb),
    E(F_SA_Q, F_SA_Q, F_CANONICAL, F_SA_Q, F_QB_HPPA_Q));
  CHECK32(
    "fminf_qa_sb",
    fminf(fqa, fsb),
    E(F_QA, F_SB_Q, F_CANONICAL, F_SB_Q, F_QA_HPPA_Q));
  CHECK32(
    "fminf_sb_sa",
    fminf(fsb, fsa),
    E(F_SB_Q, F_SB_Q, F_CANONICAL, F_SA_Q, F_SB));
  CHECK32(
    "fminf_sa_one",
    fminf(fsa, fone),
    E(F_SA_Q, F_SA_Q, F_CANONICAL, F_SA_Q, F_ONE));
  CHECK32(
    "fminf_qa_one",
    fminf(fqa, fone),
    E(F_ONE, F_ONE, F_ONE, F_ONE, F_QA_HPPA_Q));
  CHECKLD(
    "fmaxl_qa_qb", fmaxl(lqa, lqb), E(L_QA, L_QA, L_QA, L_QA, L_QA_HPPA_Q));
  CHECKLD(
    "fmaxl_sa_qb",
    fmaxl(lsa, lqb),
    E(L_SA_Q, L_SA_Q, L_CANONICAL, L_SA_Q, L_QB_HPPA_Q));
  CHECKLD(
    "fmaxl_qa_sb",
    fmaxl(lqa, lsb),
    E(L_QA, L_SB_Q, L_CANONICAL, L_SB_Q, L_QA_HPPA_Q));
  CHECKLD(
    "fmaxl_sb_sa",
    fmaxl(lsb, lsa),
    E(L_SB_Q, L_SB_Q, L_CANONICAL, L_SA_Q, L_SB));
  CHECKLD(
    "fmaxl_sa_one",
    fmaxl(lsa, lone),
    E(L_SA_Q, L_SA_Q, L_CANONICAL, L_SA_Q, L_ONE));
  CHECKLD(
    "fmaxl_qa_one",
    fmaxl(lqa, lone),
    E(L_ONE, L_ONE, L_ONE, L_ONE, L_QA_HPPA_Q));
  CHECKLD(
    "fminl_qa_qb", fminl(lqa, lqb), E(L_QA, L_QA, L_QA, L_QA, L_QA_HPPA_Q));
  CHECKLD(
    "fminl_sa_qb",
    fminl(lsa, lqb),
    E(L_SA_Q, L_SA_Q, L_CANONICAL, L_SA_Q, L_QB_HPPA_Q));
  CHECKLD(
    "fminl_qa_sb",
    fminl(lqa, lsb),
    E(L_QA, L_SB_Q, L_CANONICAL, L_SB_Q, L_QA_HPPA_Q));
  CHECKLD(
    "fminl_sb_sa",
    fminl(lsb, lsa),
    E(L_SB_Q, L_SB_Q, L_CANONICAL, L_SA_Q, L_SB));
  CHECKLD(
    "fminl_sa_one",
    fminl(lsa, lone),
    E(L_SA_Q, L_SA_Q, L_CANONICAL, L_SA_Q, L_ONE));
  CHECKLD(
    "fminl_qa_one",
    fminl(lqa, lone),
    E(L_ONE, L_ONE, L_ONE, L_ONE, L_QA_HPPA_Q));
  return 0;
}
