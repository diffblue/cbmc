// AArch64 data processing, condition codes, and branches, each compared with
// a C reference on concrete inputs. All assertions hold on qemu-aarch64.
typedef unsigned long u64;
typedef unsigned int u32;

static u64 mk_nzcv(int n, int z, int c, int v)
{
  return ((u64)n << 31) | ((u64)z << 30) | ((u64)c << 29) | ((u64)v << 28);
}

static u64 mask_of(int w)
{
  return w == 64 ? ~0ul : ((1ul << w) - 1);
}

// the flags computed by the last call of ref_add, ref_sub, or ref_logic
static u64 ref_flags;

// a + b in w bits, with the flags of adds
static u64 ref_add(u64 a, u64 b, int w)
{
  u64 m = mask_of(w);
  a &= m;
  b &= m;
  u64 r = (a + b) & m;
  int c = r < a;
  int v = (((a ^ r) & (b ^ r)) >> (w - 1)) & 1;
  ref_flags = mk_nzcv((r >> (w - 1)) & 1, r == 0, c, v);
  return r;
}

// a - b in w bits, with the flags of subs
static u64 ref_sub(u64 a, u64 b, int w)
{
  u64 m = mask_of(w);
  a &= m;
  b &= m;
  u64 r = (a - b) & m;
  int c = a >= b;
  int v = (((a ^ b) & (a ^ r)) >> (w - 1)) & 1;
  ref_flags = mk_nzcv((r >> (w - 1)) & 1, r == 0, c, v);
  return r;
}

static u64 ref_logic(u64 r, int w)
{
  r &= mask_of(w);
  ref_flags = mk_nzcv((r >> (w - 1)) & 1, r == 0, 0, 0);
  return r;
}

// the flags read by mrs after the last FLAGOP function
static u64 asm_flags;

// the result and the flags (via mrs) of an instruction
#define FLAGOP(name, insn)                                                     \
  static u64 name(u64 a, u64 b)                                                \
  {                                                                            \
    u64 r, g;                                                                  \
    __asm__(insn "\n mrs %1, nzcv"                                             \
            : "=&r"(r), "=&r"(g)                                               \
            : "r"(a), "r"(b)                                                   \
            : "cc");                                                           \
    asm_flags = g;                                                             \
    return r;                                                                  \
  }

FLAGOP(adds_x, "adds %0, %2, %3")
FLAGOP(adds_w, "adds %w0, %w2, %w3")
FLAGOP(subs_x, "subs %0, %2, %3")
FLAGOP(subs_w, "subs %w0, %w2, %w3")
FLAGOP(adds_x_lsl, "adds %0, %2, %3, lsl #7")
FLAGOP(subs_w_asr, "subs %w0, %w2, %w3, asr #5")
FLAGOP(subs_imm, "subs %w0, %w2, #4095")
FLAGOP(adds_imm_neg, "adds %w0, %w2, #-1")
FLAGOP(cmp_x, "cmp %2, %3\n mov %0, #0")
FLAGOP(cmp_w, "cmp %w2, %w3\n mov %0, #0")
FLAGOP(cmp_imm_neg, "cmp %2, #-5\n mov %0, #0")
FLAGOP(cmn_x, "cmn %2, %3\n mov %0, #0")
FLAGOP(cmn_w, "cmn %w2, %w3\n mov %0, #0")
FLAGOP(negs_x, "negs %0, %3")
FLAGOP(negs_w, "negs %w0, %w3")
FLAGOP(ands_w, "ands %w0, %w2, %w3, lsl #3")
FLAGOP(bics_x, "bics %0, %2, %3")
FLAGOP(tst_x, "tst %2, %3\n mov %0, #0")

#define CHECKFLAG(name, refexpr)                                               \
  do                                                                           \
  {                                                                            \
    u64 r1 = name(a, b);                                                       \
    u64 r2 = refexpr;                                                          \
    __CPROVER_assert(r1 == r2 && asm_flags == ref_flags, #name);               \
  } while(0)

static void check_flags(u64 a, u64 b)
{
  CHECKFLAG(adds_x, ref_add(a, b, 64));
  CHECKFLAG(adds_w, ref_add(a, b, 32));
  CHECKFLAG(subs_x, ref_sub(a, b, 64));
  CHECKFLAG(subs_w, ref_sub(a, b, 32));
  CHECKFLAG(adds_x_lsl, ref_add(a, b << 7, 64));
  CHECKFLAG(subs_w_asr, ref_sub(a, (u64)(u32)((int)(u32)b >> 5), 32));
  CHECKFLAG(subs_imm, ref_sub(a, 4095, 32));
  CHECKFLAG(adds_imm_neg, ref_add(a, 0xffffffff, 32));
  CHECKFLAG(cmp_x, (ref_sub(a, b, 64), 0));
  CHECKFLAG(cmp_w, (ref_sub(a, b, 32), 0));
  CHECKFLAG(cmp_imm_neg, (ref_add(a, 5, 64), 0));
  CHECKFLAG(cmn_x, (ref_add(a, b, 64), 0));
  CHECKFLAG(cmn_w, (ref_add(a, b, 32), 0));
  CHECKFLAG(negs_x, ref_sub(0, b, 64));
  CHECKFLAG(negs_w, ref_sub(0, b, 32));
  CHECKFLAG(ands_w, ref_logic(a & (b << 3), 32));
  CHECKFLAG(bics_x, ref_logic(a & ~b, 64));
  CHECKFLAG(tst_x, (ref_logic(a & b, 64), 0));
}

// condition codes: cset after cmp, csetm after cmn, b.cond, and flag outputs
static int ref_cond(int cc, u64 f)
{
  int n = (f >> 31) & 1, z = (f >> 30) & 1, c = (f >> 29) & 1,
      v = (f >> 28) & 1;
  switch(cc)
  {
  case 0:
    return z;
  case 1:
    return !z;
  case 2:
    return c;
  case 3:
    return !c;
  case 4:
    return n;
  case 5:
    return !n;
  case 6:
    return v;
  case 7:
    return !v;
  case 8:
    return c && !z;
  case 9:
    return !c || z;
  case 10:
    return n == v;
  case 11:
    return n != v;
  case 12:
    return !z && n == v;
  default:
    return z || n != v;
  }
}

#define COND(cc, idx)                                                          \
  static u64 cset_##cc(u64 a, u64 b)                                           \
  {                                                                            \
    u64 r;                                                                     \
    __asm__("cmp %1, %2\n cset %0, " #cc : "=r"(r) : "r"(a), "r"(b) : "cc");   \
    return r;                                                                  \
  }                                                                            \
  static u64 csetm_##cc(u64 a, u64 b)                                          \
  {                                                                            \
    u64 r;                                                                     \
    __asm__("cmn %w1, %w2\n csetm %w0, " #cc                                   \
            : "=r"(r)                                                          \
            : "r"(a), "r"(b)                                                   \
            : "cc");                                                           \
    return r;                                                                  \
  }                                                                            \
  static u64 bcc_##cc(u64 a, u64 b)                                            \
  {                                                                            \
    u64 r;                                                                     \
    __asm__("subs %0, %1, %2\n mov %0, #1\n b." #cc " 1f\n mov %0, #0\n1:"     \
            : "=&r"(r)                                                         \
            : "r"(a), "r"(b)                                                   \
            : "cc");                                                           \
    return r;                                                                  \
  }                                                                            \
  static int flag_output_##cc(u64 a, u64 b)                                    \
  {                                                                            \
    int r;                                                                     \
    __asm__("cmp %1, %2" : "=@cc" #cc(r) : "r"(a), "r"(b));                    \
    return r;                                                                  \
  }                                                                            \
  static void check_cond_##cc(u64 a, u64 b)                                    \
  {                                                                            \
    ref_sub(a, b, 64);                                                         \
    u64 f = ref_flags;                                                         \
    ref_add(a, b, 32);                                                         \
    u64 g = ref_flags;                                                         \
    __CPROVER_assert(cset_##cc(a, b) == (u64)ref_cond(idx, f), "cset " #cc);   \
    __CPROVER_assert(                                                          \
      csetm_##cc(a, b) == (ref_cond(idx, g) ? 0xfffffffful : 0),               \
      "csetm " #cc);                                                           \
    __CPROVER_assert(bcc_##cc(a, b) == (u64)ref_cond(idx, f), "b." #cc);       \
    __CPROVER_assert(flag_output_##cc(a, b) == ref_cond(idx, f), "@cc" #cc);   \
  }

COND(eq, 0)
COND(ne, 1)
COND(hs, 2)
COND(lo, 3)
COND(mi, 4)
COND(pl, 5)
COND(vs, 6)
COND(vc, 7)
COND(hi, 8)
COND(ls, 9)
COND(ge, 10)
COND(lt, 11)
COND(gt, 12)
COND(le, 13)

static void check_conds(u64 a, u64 b)
{
  check_cond_eq(a, b);
  check_cond_ne(a, b);
  check_cond_hs(a, b);
  check_cond_lo(a, b);
  check_cond_mi(a, b);
  check_cond_pl(a, b);
  check_cond_vs(a, b);
  check_cond_vc(a, b);
  check_cond_hi(a, b);
  check_cond_ls(a, b);
  check_cond_ge(a, b);
  check_cond_lt(a, b);
  check_cond_gt(a, b);
  check_cond_le(a, b);
}

// conditional selects
#define CSELOP(name, insn)                                                     \
  static u64 name(u64 a, u64 b, u64 c, u64 d)                                  \
  {                                                                            \
    u64 r;                                                                     \
    __asm__("cmp %1, %2\n" insn                                                \
            : "=&r"(r)                                                         \
            : "r"(a), "r"(b), "r"(c), "r"(d)                                   \
            : "cc");                                                           \
    return r;                                                                  \
  }

CSELOP(csel_gt, "csel %0, %3, %4, gt")
CSELOP(csinc_lt, "csinc %0, %3, %4, lt")
CSELOP(csinv_w_hi, "csinv %w0, %w3, %w4, hi")
CSELOP(csneg_ls, "csneg %0, %3, %4, ls")
CSELOP(csneg_w_eq, "csneg %w0, %w3, %w4, eq")
CSELOP(csinc_nv, "csinc %0, %3, %4, nv")
CSELOP(csetm_x_vs, "csetm %0, vs")

static void check_csel(u64 a, u64 b, u64 c, u64 d)
{
  ref_sub(a, b, 64);
  u64 f = ref_flags;
  __CPROVER_assert(csel_gt(a, b, c, d) == (ref_cond(12, f) ? c : d), "csel gt");
  __CPROVER_assert(
    csinc_lt(a, b, c, d) == (ref_cond(11, f) ? c : d + 1), "csinc lt");
  __CPROVER_assert(
    csinv_w_hi(a, b, c, d) == (u64)(u32)(ref_cond(8, f) ? c : ~d),
    "csinv w hi");
  __CPROVER_assert(
    csneg_ls(a, b, c, d) == (ref_cond(9, f) ? c : -d), "csneg ls");
  __CPROVER_assert(
    csneg_w_eq(a, b, c, d) == (u64)(u32)(ref_cond(0, f) ? c : -d),
    "csneg w eq");
  __CPROVER_assert(csinc_nv(a, b, c, d) == c, "csinc nv");
  __CPROVER_assert(
    csetm_x_vs(a, b, c, d) == (ref_cond(6, f) ? ~0ul : 0), "csetm x vs");
}

// shifts, rotates, and moves
#define BINOP(name, insn)                                                      \
  static u64 name(u64 a, u64 b)                                                \
  {                                                                            \
    u64 r;                                                                     \
    __asm__(insn : "=&r"(r) : "r"(a), "r"(b));                                 \
    return r;                                                                  \
  }

BINOP(lsl_x, "lsl %0, %1, %2")
BINOP(lsr_x, "lsr %0, %1, %2")
BINOP(asr_x, "asr %0, %1, %2")
BINOP(ror_x, "ror %0, %1, %2")
BINOP(lsl_w, "lsl %w0, %w1, %w2")
BINOP(lsr_w, "lsr %w0, %w1, %w2")
BINOP(asr_w, "asr %w0, %w1, %w2")
BINOP(ror_w, "ror %w0, %w1, %w2")
BINOP(ror_x_imm, "ror %0, %1, #13")
BINOP(ror_w_imm, "ror %w0, %w1, #31")
BINOP(asr_x_imm, "asr %0, %1, #63")
BINOP(asr_w_imm, "asr %w0, %w1, #7")
BINOP(orn_x, "orn %0, %1, %2, lsr #3")
BINOP(bic_w, "bic %w0, %w1, %w2, asr #2")
BINOP(mvn_w, "mvn %w0, %w1")
BINOP(mvn_x, "mvn %0, %2")
BINOP(neg_x, "neg %0, %1")
BINOP(neg_w, "neg %w0, %w1")
BINOP(movk_x, "mov %0, %1\n movk %0, #0xbeef, lsl #32")
BINOP(movn_x, "movn %0, #0x1234, lsl #48")
BINOP(movn_w, "movn %w0, #0x1234, lsl #16")
BINOP(movz_w, "mov %0, %1\n movz %w0, #0xffff")

static u64 ror64(u64 x, unsigned n)
{
  n &= 63;
  return n ? (x >> n) | (x << (64 - n)) : x;
}

static u32 ror32(u32 x, unsigned n)
{
  n &= 31;
  return n ? (x >> n) | (x << (32 - n)) : x;
}

static void check_shifts(u64 a, u64 b)
{
  __CPROVER_assert(lsl_x(a, b) == a << (b & 63), "lsl x");
  __CPROVER_assert(lsr_x(a, b) == a >> (b & 63), "lsr x");
  __CPROVER_assert(asr_x(a, b) == (u64)((long)a >> (b & 63)), "asr x");
  __CPROVER_assert(ror_x(a, b) == ror64(a, b), "ror x");
  __CPROVER_assert(lsl_w(a, b) == (u64)(u32)((u32)a << (b & 31)), "lsl w");
  __CPROVER_assert(lsr_w(a, b) == (u64)((u32)a >> (b & 31)), "lsr w");
  __CPROVER_assert(asr_w(a, b) == (u64)(u32)((int)(u32)a >> (b & 31)), "asr w");
  __CPROVER_assert(ror_w(a, b) == (u64)ror32((u32)a, b), "ror w");
  __CPROVER_assert(ror_x_imm(a, b) == ror64(a, 13), "ror x imm");
  __CPROVER_assert(ror_w_imm(a, b) == (u64)ror32((u32)a, 31), "ror w imm");
  __CPROVER_assert(asr_x_imm(a, b) == (u64)((long)a >> 63), "asr x imm");
  __CPROVER_assert(
    asr_w_imm(a, b) == (u64)(u32)((int)(u32)a >> 7), "asr w imm");
  __CPROVER_assert(orn_x(a, b) == (a | ~(b >> 3)), "orn x");
  __CPROVER_assert(
    bic_w(a, b) == (u64)(u32)(a & ~(u32)((int)(u32)b >> 2)), "bic w");
  __CPROVER_assert(mvn_w(a, b) == (u64)(u32)~a, "mvn w");
  __CPROVER_assert(mvn_x(a, b) == ~b, "mvn x");
  __CPROVER_assert(neg_x(a, b) == -a, "neg x");
  __CPROVER_assert(neg_w(a, b) == (u64)(u32)-a, "neg w");
  __CPROVER_assert(
    movk_x(a, b) == ((a & ~0xffff00000000ul) | 0xbeef00000000ul), "movk x");
  __CPROVER_assert(movn_x(a, b) == ~0x1234000000000000ul, "movn x");
  __CPROVER_assert(movn_w(a, b) == (u64)(u32)~0x12340000u, "movn w");
  __CPROVER_assert(movz_w(a, b) == 0xffff, "movz w");
}

// branches on registers
#define BRANCH(name, insn)                                                     \
  static u64 name(u64 a)                                                       \
  {                                                                            \
    u64 r;                                                                     \
    __asm__("mov %0, #1\n " insn " 1f\n mov %0, #0\n1:" : "=&r"(r) : "r"(a));  \
    return r;                                                                  \
  }

BRANCH(cbz_w, "cbz %w1,")
BRANCH(cbnz_x, "cbnz %1,")
BRANCH(tbz_63, "tbz %1, #63,")
BRANCH(tbnz_31, "tbnz %w1, #31,")
BRANCH(tbnz_40, "tbnz %1, #40,")
BRANCH(tbz_0, "tbz %w1, #0,")

static void check_branches(u64 a)
{
  __CPROVER_assert(cbz_w(a) == ((u32)a == 0), "cbz w");
  __CPROVER_assert(cbnz_x(a) == (a != 0), "cbnz x");
  __CPROVER_assert(tbz_63(a) == !((a >> 63) & 1), "tbz 63");
  __CPROVER_assert(tbnz_31(a) == ((a >> 31) & 1), "tbnz 31");
  __CPROVER_assert(tbnz_40(a) == ((a >> 40) & 1), "tbnz 40");
  __CPROVER_assert(tbz_0(a) == !(a & 1), "tbz 0");
}

// asm goto
static int lt_signed(u64 a, u64 b)
{
  __asm__ goto("cmp %0, %1\n b.lt %l[yes]" : : "r"(a), "r"(b) : "cc" : yes);
  return 0;
yes:
  return 1;
}

static int classify(u64 a)
{
  __asm__ goto("cbz %0, %l[zero]\n tbnz %0, #63, %l[negative]"
               :
               : "r"(a)
               :
               : zero, negative);
  return 2;
zero:
  return 0;
negative:
  return 1;
}

static void check_asm_goto(u64 a, u64 b)
{
  __CPROVER_assert(lt_signed(a, b) == ((long)a < (long)b), "b.lt to C label");
  __CPROVER_assert(
    classify(a) == (a == 0        ? 0
                    : (long)a < 0 ? 1
                                  : 2),
    "cbz, tbnz to C labels");
}

int main(void)
{
  // carry, overflow, zero, and negative results in 64 and 32 bits
  check_flags(5, 7);
  check_flags(0x7ffffffffffffffful, 1);
  check_flags(0xfffffffffffffffful, 1);
  check_flags(0x8000000000000000ul, 0x8000000000000000ul);
  check_flags(0, 1);
  check_flags(0, 0);
  check_flags(1, 0x8000000000000000ul);
  check_flags(0x7fffffff, 1);
  check_flags(0xffffffff, 0x80000001);
  check_flags(0x80000000, 1);
  check_flags(0xfffffffffffffffbul, 0x00000000fffffffful);

  // each condition holds for some of the inputs and fails for others
  check_conds(5, 7);
  check_conds(7, 5);
  check_conds(5, 5);
  check_conds(0x8000000000000000ul, 1);
  check_conds(1, 0x8000000000000000ul);
  check_conds(0x7fffffff, 1);

  check_csel(5, 7, 0x1234, 0x8000000000000001ul);
  check_csel(7, 5, 0x1234, 0x8000000000000001ul);
  check_csel(5, 5, 0x1234, 0x8000000000000001ul);
  check_csel(0x8000000000000000ul, 1, 0xfffffffffffffffful, 3);
  check_csel(1, 0x8000000000000000ul, 0xfffffffffffffffful, 3);

  check_shifts(0x8000000000000001ul, 0);
  check_shifts(0xf0f0f0f08f0f0f0ful, 1);
  check_shifts(0xf0f0f0f08f0f0f0ful, 31);
  check_shifts(0x8000000000000001ul, 32);
  check_shifts(0x7ffffffffffffffful, 63);
  check_shifts(0x123456789abcdef0ul, 65);

  check_branches(0);
  check_branches(0x8000000000000000ul);
  check_branches(0x80000000);
  check_branches(0x10000000001ul);

  check_asm_goto(0, 1);
  check_asm_goto(0x8000000000000000ul, 0x7ffffffffffffffful);
  check_asm_goto(5, 3);

  return 0;
}
