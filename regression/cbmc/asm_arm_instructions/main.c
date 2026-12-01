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

int main(void)
{
  width_qualifiers();
  shift_carry();
  return 0;
}
