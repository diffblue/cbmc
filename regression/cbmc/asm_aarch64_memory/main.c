// AArch64 loads, stores, and atomics, each compared with a C reference on
// concrete inputs. All assertions hold on qemu-aarch64.
typedef unsigned long u64;
typedef unsigned int u32;

u64 buf[2];
u64 expected[2];

static u64 mask_of(int w)
{
  return w == 64 ? ~0ul : ((1ul << w) - 1);
}

// the size bytes at byte offset off of buf, sign-extended if sgn
static u64 rd(int off, int size, int sgn)
{
  u64 v = buf[off / 8] >> ((off % 8) * 8);
  if(size < 8)
  {
    v &= mask_of(size * 8);
    if(sgn && ((v >> (size * 8 - 1)) & 1))
      v |= ~0ul << (size * 8);
  }
  return v;
}

#define LD(name, insn)                                                         \
  static u64 name(u64 *p)                                                      \
  {                                                                            \
    u64 r;                                                                     \
    __asm__ volatile(insn : "=&r"(r) : "r"(p) : "memory");                     \
    return r;                                                                  \
  }

LD(ldrb_w, "mov %0, #-1\n ldrb %w0, [%1, #1]")
LD(ldrh_w, "mov %0, #-1\n ldrh %w0, [%1, #2]")
LD(ldrsb_w, "mov %0, #-1\n ldrsb %w0, [%1, #3]")
LD(ldrsb_x, "ldrsb %0, [%1, #7]")
LD(ldrsh_w, "mov %0, #-1\n ldrsh %w0, [%1, #6]")
LD(ldrsh_x, "ldrsh %0, [%1, #4]")
LD(ldrsw_x, "ldrsw %0, [%1, #4]")
LD(ldr_w, "mov %0, #-1\n ldr %w0, [%1, #4]")
LD(ldr_x, "ldr %0, [%1, #8]")
LD(ldur_x, "add %0, %1, #12\n ldur %0, [%0, #-4]")
LD(ldurb_w, "add %0, %1, #9\n ldurb %w0, [%0, #-2]")
LD(ldurh_w, "ldurh %w0, [%1, #3]")
LD(ldar_w, "ldar %w0, [%1]")
LD(ldar_x, "ldar %0, [%1]")
LD(ldarb, "ldarb %w0, [%1]")
LD(ldarh, "ldarh %w0, [%1]")
LD(ldapr_x, "ldapr %0, [%1]")
LD(ldxrb, "ldxrb %w0, [%1]\n clrex")
LD(ldaxrh, "ldaxrh %w0, [%1]\n clrex")

static void check_loads(void)
{
  __CPROVER_assert(ldrb_w(buf) == rd(1, 1, 0), "ldrb w");
  __CPROVER_assert(ldrh_w(buf) == rd(2, 2, 0), "ldrh w");
  __CPROVER_assert(ldrsb_w(buf) == (u32)rd(3, 1, 1), "ldrsb w");
  __CPROVER_assert(ldrsb_x(buf) == rd(7, 1, 1), "ldrsb x");
  __CPROVER_assert(ldrsh_w(buf) == (u32)rd(6, 2, 1), "ldrsh w");
  __CPROVER_assert(ldrsh_x(buf) == rd(4, 2, 1), "ldrsh x");
  __CPROVER_assert(ldrsw_x(buf) == rd(4, 4, 1), "ldrsw x");
  __CPROVER_assert(ldr_w(buf) == rd(4, 4, 0), "ldr w");
  __CPROVER_assert(ldr_x(buf) == rd(8, 8, 0), "ldr x");
  __CPROVER_assert(ldur_x(buf) == rd(8, 8, 0), "ldur x");
  __CPROVER_assert(ldurb_w(buf) == rd(7, 1, 0), "ldurb w");
  __CPROVER_assert(ldurh_w(buf) == rd(3, 2, 0), "ldurh w");
  __CPROVER_assert(ldar_w(buf) == rd(0, 4, 0), "ldar w");
  __CPROVER_assert(ldar_x(buf + 1) == rd(8, 8, 0), "ldar x");
  __CPROVER_assert(ldarb(buf) == rd(0, 1, 0), "ldarb");
  __CPROVER_assert(ldarh(buf + 1) == rd(8, 2, 0), "ldarh");
  __CPROVER_assert(ldapr_x(buf) == rd(0, 8, 0), "ldapr x");
  __CPROVER_assert(ldxrb(buf) == rd(0, 1, 0), "ldxrb");
  __CPROVER_assert(ldaxrh(buf) == rd(0, 2, 0), "ldaxrh");
}

#define ST(name, insn)                                                         \
  static void name(u64 *p, u64 v)                                              \
  {                                                                            \
    __asm__ volatile(insn : : "r"(p), "r"(v) : "memory");                      \
  }

ST(strb_w, "strb %w1, [%0, #3]")
ST(strh_w, "strh %w1, [%0, #6]")
ST(str_w, "str %w1, [%0, #4]")
ST(str_x, "str %1, [%0, #8]")
ST(stlr_x, "stlr %1, [%0]")
ST(stlr_w, "stlr %w1, [%0]")
ST(stlrb, "stlrb %w1, [%0]")
ST(stlrh, "stlrh %w1, [%0]")
ST(stur_w, "stur %w1, [%0, #-4]")
ST(sturb, "sturb %w1, [%0, #-1]")
ST(sturh, "sturh %w1, [%0, #5]")

// the st forms of the LSE atomics do not return the old value
ST(stadd_x, "stadd %1, [%0]")
ST(staddlb, "staddlb %w1, [%0]")
ST(stclrh, "stclrh %w1, [%0]")
ST(steor_w, "steor %w1, [%0]")
ST(stsetlb, "stsetlb %w1, [%0]")
ST(stsmaxlh, "stsmaxlh %w1, [%0]")
ST(stsmin_x, "stsmin %1, [%0]")
ST(stumaxb, "stumaxb %w1, [%0]")
ST(stuminl_w, "stuminl %w1, [%0]")

// LSE atomics: the old value is returned, the new value is in memory
#define LSE(name, insn)                                                        \
  static u64 name(u64 *p, u64 v)                                               \
  {                                                                            \
    u64 old;                                                                   \
    __asm__ volatile(insn : "=&r"(old) : "r"(p), "r"(v) : "memory");           \
    return old;                                                                \
  }

LSE(ldadd_x, "ldadd %2, %0, [%1]")
LSE(ldaddal_w, "ldaddal %w2, %w0, [%1]")
LSE(ldaddb, "ldaddb %w2, %w0, [%1]")
LSE(ldaddlh, "ldaddlh %w2, %w0, [%1]")
LSE(ldclra_x, "ldclra %2, %0, [%1]")
LSE(ldclrb, "ldclrb %w2, %w0, [%1]")
LSE(ldeorlh, "ldeorlh %w2, %w0, [%1]")
LSE(ldeorab, "ldeorab %w2, %w0, [%1]")
LSE(ldsetb, "ldsetb %w2, %w0, [%1]")
LSE(ldseth, "ldseth %w2, %w0, [%1]")
LSE(ldsmax_x, "ldsmax %2, %0, [%1]")
LSE(ldsmaxb, "ldsmaxb %w2, %w0, [%1]")
LSE(ldsminal_w, "ldsminal %w2, %w0, [%1]")
LSE(ldsminah, "ldsminah %w2, %w0, [%1]")
LSE(ldumax_w, "ldumax %w2, %w0, [%1]")
LSE(ldumaxb, "ldumaxb %w2, %w0, [%1]")
LSE(lduminl_x, "lduminl %2, %0, [%1]")
LSE(lduminh, "lduminh %w2, %w0, [%1]")
LSE(swpal_x, "swpal %2, %0, [%1]")
LSE(swph, "swph %w2, %w0, [%1]")
LSE(swpb, "swpb %w2, %w0, [%1]")

// cas: Rs is compared with memory and receives the old value
#define CAS(name, insn)                                                        \
  static u64 name(u64 *p, u64 cmp, u64 nv)                                     \
  {                                                                            \
    __asm__ volatile(insn : "+&r"(cmp) : "r"(p), "r"(nv) : "memory");          \
    return cmp;                                                                \
  }

CAS(casal_x, "casal %0, %2, [%1]")
CAS(cas_w, "cas %w0, %w2, [%1]")
CAS(casab, "casab %w0, %w2, [%1]")
CAS(caslh, "caslh %w0, %w2, [%1]")
CAS(casb, "casb %w0, %w2, [%1]")

// replace the size bytes at byte offset off of expected by v
static void wr(int off, int size, u64 v)
{
  u64 m = mask_of(size * 8) << ((off % 8) * 8);
  expected[off / 8] = (expected[off / 8] & ~m) | ((v << ((off % 8) * 8)) & m);
}

#define CHECK_STORE(call, off, size, v, msg)                                   \
  do                                                                           \
  {                                                                            \
    expected[0] = buf[0];                                                      \
    expected[1] = buf[1];                                                      \
    call;                                                                      \
    wr(off, size, v);                                                          \
    __CPROVER_assert(buf[0] == expected[0] && buf[1] == expected[1], msg);     \
  } while(0)

static void check_stores(u64 v)
{
  CHECK_STORE(strb_w(buf, v), 3, 1, v, "strb w");
  CHECK_STORE(strh_w(buf, v), 6, 2, v, "strh w");
  CHECK_STORE(str_w(buf, v), 4, 4, v, "str w");
  CHECK_STORE(str_x(buf, v), 8, 8, v, "str x");
  CHECK_STORE(stlr_x(buf + 1, ~v), 8, 8, ~v, "stlr x");
  CHECK_STORE(stlr_w(buf, v), 0, 4, v, "stlr w");
  CHECK_STORE(stlrb(buf + 1, v), 8, 1, v, "stlrb");
  CHECK_STORE(stlrh(buf + 1, ~v), 8, 2, ~v, "stlrh");
  CHECK_STORE(stur_w(buf + 1, v), 4, 4, v, "stur w");
  CHECK_STORE(sturb(buf + 1, ~v), 7, 1, ~v, "sturb");
  CHECK_STORE(sturh(buf, v), 5, 2, v, "sturh");
}

static u64 smax(u64 a, u64 b, int w)
{
  long sa = (long)(a << (64 - w)) >> (64 - w),
       sb = (long)(b << (64 - w)) >> (64 - w);
  return sa >= sb ? a : b;
}

static u64 smin(u64 a, u64 b, int w)
{
  long sa = (long)(a << (64 - w)) >> (64 - w),
       sb = (long)(b << (64 - w)) >> (64 - w);
  return sa <= sb ? a : b;
}

// the old value o and the operand a, both of w bits, determine the new value
// new_value of the w bits of buf[0]
#define LSECHECK(fn, w, new_value)                                             \
  do                                                                           \
  {                                                                            \
    u64 m = mask_of(w);                                                        \
    u64 before = buf[0];                                                       \
    u64 o = before & m, a = v & m;                                             \
    u64 got = fn(buf, v);                                                      \
    u64 want = (before & ~m) | (m & (new_value));                              \
    __CPROVER_assert(got == o && buf[0] == want, #fn);                         \
    buf[0] = before;                                                           \
  } while(0)

static void check_lse(u64 v)
{
  LSECHECK(ldadd_x, 64, o + a);
  LSECHECK(ldaddal_w, 32, o + a);
  LSECHECK(ldaddb, 8, o + a);
  LSECHECK(ldaddlh, 16, o + a);
  LSECHECK(ldclra_x, 64, o & ~a);
  LSECHECK(ldclrb, 8, o & ~a);
  LSECHECK(ldeorlh, 16, o ^ a);
  LSECHECK(ldeorab, 8, o ^ a);
  LSECHECK(ldsetb, 8, o | a);
  LSECHECK(ldseth, 16, o | a);
  LSECHECK(ldsmax_x, 64, smax(o, a, 64));
  LSECHECK(ldsmaxb, 8, smax(o, a, 8));
  LSECHECK(ldsminal_w, 32, smin(o, a, 32));
  LSECHECK(ldsminah, 16, smin(o, a, 16));
  LSECHECK(ldumax_w, 32, o >= a ? o : a);
  LSECHECK(ldumaxb, 8, o >= a ? o : a);
  LSECHECK(lduminl_x, 64, o <= a ? o : a);
  LSECHECK(lduminh, 16, o <= a ? o : a);
  LSECHECK(swpal_x, 64, a);
  LSECHECK(swph, 16, a);
  LSECHECK(swpb, 8, a);
}

#define STCHECK(fn, w, new_value)                                              \
  do                                                                           \
  {                                                                            \
    u64 m = mask_of(w);                                                        \
    u64 before = buf[0];                                                       \
    u64 o = before & m, a = v & m;                                             \
    fn(buf, v);                                                                \
    __CPROVER_assert(buf[0] == ((before & ~m) | (m & (new_value))), #fn);      \
    buf[0] = before;                                                           \
  } while(0)

static void check_lse_st(u64 v)
{
  STCHECK(stadd_x, 64, o + a);
  STCHECK(staddlb, 8, o + a);
  STCHECK(stclrh, 16, o & ~a);
  STCHECK(steor_w, 32, o ^ a);
  STCHECK(stsetlb, 8, o | a);
  STCHECK(stsmaxlh, 16, smax(o, a, 16));
  STCHECK(stsmin_x, 64, smin(o, a, 64));
  STCHECK(stumaxb, 8, o >= a ? o : a);
  STCHECK(stuminl_w, 32, o <= a ? o : a);
}

#define CASCHECK(fn, w)                                                        \
  do                                                                           \
  {                                                                            \
    u64 m = mask_of(w);                                                        \
    u64 before = buf[0];                                                       \
    u64 got = fn(buf, c, v);                                                   \
    int eq = (before & m) == (c & m);                                          \
    u64 want = eq ? (before & ~m) | (v & m) : before;                          \
    __CPROVER_assert(got == (before & m) && buf[0] == want, #fn);              \
    buf[0] = before;                                                           \
  } while(0)

static void check_cas(u64 c, u64 v)
{
  CASCHECK(casal_x, 64);
  CASCHECK(cas_w, 32);
  CASCHECK(casab, 8);
  CASCHECK(caslh, 16);
  CASCHECK(casb, 8);
}

static void run(u64 b0, u64 b1, u64 v, u64 c)
{
  buf[0] = b0;
  buf[1] = b1;
  check_loads();
  check_stores(v);
  buf[0] = b0;
  buf[1] = b1;
  check_lse(v);
  check_lse_st(v);
  check_cas(c, v);
}

int main(void)
{
  run(0x8182838485868788ul, 0x7f00ff017e02fd03ul, 0x80ff7f0180ff7f01ul, 0);
  run(
    0x0123456789abcdeful,
    0xfedcba9876543210ul,
    0xfedcba9876543210ul,
    0x0123456789abcdeful);
  run(0x7f7f7f7f7f7f7f7ful, 0x8080808080808080ul, 0x8080808080808080ul, 0);
  run(0, 0xfffffffffffffffful, 0xfffffffffffffffful, 0x00000000ffffff00ul);
  return 0;
}
