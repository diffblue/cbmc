// Instructions and forms of the AArch32 semantics, each case in a function of
// its own; a target attribute marks cases that exist in one instruction set
// only. "fails" marks properties that the architecture permits to be
// violated, so CBMC must not prove them.

unsigned nondet_unsigned(void);

// The width qualifiers .w and .n exist in unified syntax only, so that the
// add does not set the flags.
__attribute__((target("thumb"), noinline)) static void width_qualifiers(void)
{
  unsigned x = nondet_unsigned(), r;
  __asm__("cmp %1, %1\n add.w %0, %1, #1\n beq.n 1f\n mov %0, #7\n1:"
          : "=&r"(r)
          : "r"(x)
          : "cc");
  __CPROVER_assert(r == x + 1, "add.w");
}

// The shifts with an s suffix set C to the last bit shifted out, which is 0
// for lsl and lsr by more than 32; a shift by 0 keeps C.
static void shift_carry(void)
{
  unsigned x = nondet_unsigned(), r;
  _Bool c;
  __asm__("lsls %0, %2, #1" : "=r"(r), "=@cccs"(c) : "r"(x));
  __CPROVER_assert(c == x >> 31, "lsls #1");
  __asm__("lsrs %0, %2, #32" : "=r"(r), "=@cccs"(c) : "r"(x));
  __CPROVER_assert(c == x >> 31, "lsrs #32");
  __asm__("asrs %0, %2, #3" : "=r"(r), "=@cccs"(c) : "r"(x));
  __CPROVER_assert(c == ((x >> 2) & 1), "asrs #3");
  __asm__("rors %0, %2, #1" : "=r"(r), "=@cccs"(c) : "r"(x));
  __CPROVER_assert(c == (x & 1), "rors #1");
  // shifts by a register use its bottom byte
  __asm__("lsls %0, %2, %3" : "=r"(r), "=@cccs"(c) : "r"(x), "r"(0x120));
  __CPROVER_assert(c == (x & 1), "lsls by 32");
  __asm__("lsrs %0, %2, %3" : "=r"(r), "=@cccs"(c) : "r"(x), "r"(33));
  __CPROVER_assert(!c && r == 0, "lsrs by 33");
  __asm__("asrs %0, %2, %3" : "=r"(r), "=@cccs"(c) : "r"(x), "r"(200));
  __CPROVER_assert(c == x >> 31, "asrs by 200");
  __asm__("rors %0, %2, %3" : "=r"(r), "=@cccs"(c) : "r"(x), "r"(64));
  __CPROVER_assert(c == x >> 31 && r == x, "rors by 64");
  __asm__("cmp %2, %2\n lsrs %0, %2, %3"
          : "=r"(r), "=@cccs"(c)
          : "r"(x), "r"(0x100));
  __CPROVER_assert(c && r == x, "lsrs by 0");
}

// cbz and cbnz (T32 only) branch if a register is zero, or is not zero
__attribute__((target("thumb"), noinline)) static void compare_and_branch(void)
{
  unsigned x = nondet_unsigned(), r, s;
  __asm__(
    "mov %0, #1\n cbz %2, 1f\n mov %0, #2\n1: mov %1, #1\n"
    " cbnz %2, 2f\n mov %1, #2\n2:"
    : "=&l"(r), "=&l"(s)
    : "l"(x));
  __CPROVER_assert(r == (x == 0 ? 1 : 2), "cbz");
  __CPROVER_assert(s == (x == 0 ? 2 : 1), "cbnz");
}

// in divided syntax (A32 only), the s suffix may follow the condition
__attribute__((target("arm"), noinline)) static void divided_suffixes(void)
{
  unsigned x = nondet_unsigned(), r = 0;
  _Bool z;
  __asm__("cmp %2, #0\n addeqs %0, %0, #1" : "+r"(r), "=@cceq"(z) : "r"(x));
  __CPROVER_assert(r == (x == 0) && !z, "addeqs");
}

static void data_processing(void)
{
  unsigned x = nondet_unsigned(), y = nondet_unsigned(), mv, ng, sh, ub;
  __asm__("mvn %0, %4\n neg %1, %4\n sxth %2, %4\n uxtb %3, %4"
          : "=&r"(mv), "=&r"(ng), "=&r"(sh), "=&r"(ub)
          : "r"(x));
  __CPROVER_assert(mv == ~x && ng == -x, "mvn neg");
  __CPROVER_assert(
    sh == (unsigned)(int)(short)x && ub == (x & 0xff), "sxth uxtb");
  _Bool z, c, n;
  __asm__("cmn %3, %4"
          : "=@cceq"(z), "=@cccs"(c), "=@ccmi"(n)
          : "r"(x), "r"(y));
  __CPROVER_assert(
    z == (x + y == 0) && c == (x + y < x) && n == (x + y) >> 31, "cmn");
  __asm__("tst %2, %3" : "=@cceq"(z), "=@ccmi"(n) : "r"(x), "r"(y));
  __CPROVER_assert(z == ((x & y) == 0) && n == (x & y) >> 31, "tst");
}

// loads and stores with immediate and register offsets, and preload hints
static void loads_and_stores(void)
{
  short h[3] = {-2, 0x1234, 0};
  unsigned char b[4] = {1, 2, 3, 4};
  unsigned v, w;
  __asm__ volatile(
    "ldrsh %0, [%2]\n strh %0, [%2, #4]\n ldrb %1, [%3, %4]\n"
    " strb %1, [%3, %5]"
    : "=&r"(v), "=&r"(w)
    : "r"(h), "r"(b), "r"(2), "r"(0)
    : "memory");
  __CPROVER_assert(v == 0xfffffffeu && h[2] == -2, "ldrsh strh");
  __CPROVER_assert(w == 3 && b[0] == 3 && b[1] == 2, "register offsets");
  // preload hints do not access memory
  __asm__ volatile("pld [%0]\n pld [%0, #64]" : : "r"(b));
  __CPROVER_assert(b[0] == 3, "pld");
}

// exclusive loads and stores of bytes and halfwords
static void exclusive_bytes_and_halfwords(void)
{
  unsigned char b = 0xff;
  unsigned short h = 0xffff;
  unsigned v, s, w, t;
  __asm__ volatile(
    "ldrexb %0, [%4]\n add %0, %0, #1\n strexb %1, %0, [%4]\n"
    " ldrexh %2, [%5]\n add %2, %2, #2\n strexh %3, %2, [%5]"
    : "=&r"(v), "=&r"(s), "=&r"(w), "=&r"(t)
    : "r"(&b), "r"(&h)
    : "memory");
  __CPROVER_assert(v == 0x100 && w == 0x10001, "ldrexb ldrexh");
  __CPROVER_assert((s == 0) == (b == 0), "strexb");
  __CPROVER_assert((t == 0) == (h == 1), "strexh");
  // the store-exclusive may fail spuriously
  __CPROVER_assert(b == 0, "strexb stores"); // fails
}

// asm goto jumps to a label of its label list
static int is_nonzero(unsigned x)
{
  __asm__ goto("cmp %0, #0\n beq %l[zero]" : : "r"(x) : "cc" : zero);
  return 1;
zero:
  return 0;
}

static void asm_goto(void)
{
  unsigned x = nondet_unsigned();
  __CPROVER_assert(is_nonzero(x) == (x != 0), "asm goto");
}

int main(void)
{
  width_qualifiers();
  shift_carry();
  compare_and_branch();
  divided_suffixes();
  data_processing();
  loads_and_stores();
  exclusive_bytes_and_halfwords();
  asm_goto();
  return 0;
}
