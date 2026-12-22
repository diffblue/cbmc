// AArch64 loads and stores of register pairs. All assertions hold on hardware
// (qemu-aarch64, for code compiled by Clang). CBMC proves those in
// interpreted(), and fails those in approximated(), whose statements it does
// not interpret.

#include <stdint.h>

void interpreted(void)
{
  // the base register is the first destination
  {
    uint64_t m[4] = {
      0x1111111111111111ull,
      0x2222222222222222ull,
      0x3333333333333333ull,
      0x4444444444444444ull};
    uint64_t *p = m;
    uint64_t b;
    __asm__ volatile("ldp %0, %1, [%0, #16]" : "+r"(p), "=r"(b) : : "memory");
    __CPROVER_assert(
      (uint64_t)p == 0x3333333333333333ull && b == 0x4444444444444444ull,
      "ldp into the first base register");
  }

  // the base register is the second destination
  {
    uint64_t m[2] = {5, 6};
    uint64_t *p = m;
    uint64_t a;
    __asm__ volatile("ldp %0, %1, [%1]" : "=&r"(a), "+r"(p) : : "memory");
    __CPROVER_assert(a == 5 && (uint64_t)p == 6, "ldp into the second base");
  }

  // w registers are zero-extended into the x registers
  {
    uint32_t m[2] = {0x80000001u, 0xfffffffeu};
    uint64_t a = ~0ull, b = ~0ull;
    __asm__ volatile("ldp %w0, %w1, [%2]"
                     : "+r"(a), "+r"(b)
                     : "r"(m)
                     : "memory");
    __CPROVER_assert(a == 0x80000001ull && b == 0xfffffffeull, "ldp of words");
  }

  // ldpsw sign-extends, with a negative offset
  {
    uint32_t m[3] = {0x80000001u, 0x7fffffffu, 0};
    uint64_t a, b;
    __asm__ volatile("ldpsw %0, %1, [%2, #-8]"
                     : "=r"(a), "=r"(b)
                     : "r"(m + 2)
                     : "memory");
    __CPROVER_assert(a == 0xffffffff80000001ull && b == 0x7fffffffull, "ldpsw");
  }

  // stp of w registers writes four bytes each
  {
    uint32_t m[3] = {1, 2, 3};
    uint64_t a = 0xaaaaaaaa11111111ull, b = 0xbbbbbbbb22222222ull;
    __asm__ volatile("stp %w1, %w2, [%0]"
                     :
                     : "r"(m), "r"(a), "r"(b)
                     : "memory");
    __CPROVER_assert(
      m[0] == 0x11111111u && m[1] == 0x22222222u && m[2] == 3, "stp of words");
  }

  // stp of xzr
  {
    uint64_t m[2] = {7, 8};
    __asm__ volatile("stp xzr, %1, [%0]" : : "r"(m), "r"(9ull) : "memory");
    __CPROVER_assert(m[0] == 0 && m[1] == 9, "stp of xzr");
  }

  // stp of the base register
  {
    uint64_t m[2] = {0, 0};
    __asm__ volatile("stp %0, %0, [%0]" : : "r"(m) : "memory");
    __CPROVER_assert(
      m[0] == (uint64_t)m && m[1] == (uint64_t)m, "stp of the base register");
  }

  // ldnp and stnp
  {
    uint64_t s[2] = {10, 20}, d[2] = {0, 0};
    uint64_t a, b;
    __asm__ volatile("ldnp %0, %1, [%2]\n stnp %1, %0, [%3]"
                     : "=&r"(a), "=&r"(b)
                     : "r"(s), "r"(d)
                     : "memory");
    __CPROVER_assert(
      a == 10 && b == 20 && d[0] == 20 && d[1] == 10, "ldnp and stnp");
  }

  // a memory operand
  {
    uint64_t m[2] = {11, 12};
    uint64_t a, b;
    __asm__ volatile("ldp %0, %1, %2" : "=r"(a), "=r"(b) : "Q"(m) : "memory");
    __CPROVER_assert(a == 11 && b == 12, "ldp of a memory operand");
  }
}

void approximated(void)
{
  // pre-index with writeback
  {
    uint64_t m[4] = {1, 2, 3, 4};
    uint64_t *p = m;
    uint64_t a, b;
    __asm__ volatile("ldp %1, %2, [%0, #16]!"
                     : "+r"(p), "=r"(a), "=r"(b)
                     :
                     : "memory");
    __CPROVER_assert(p == m + 2 && a == 3 && b == 4, "ldp with pre-index");
  }

  // post-index with writeback
  {
    uint64_t m[2] = {0, 0};
    uint64_t *p = m;
    __asm__ volatile("stp %1, %2, [%0], #16"
                     : "+r"(p)
                     : "r"(7ull), "r"(8ull)
                     : "memory");
    __CPROVER_assert(p == m + 2 && m[0] == 7 && m[1] == 8, "stp post-index");
  }

  // a pair of SIMD&FP registers
  {
    uint64_t m[2] = {13, 14}, d[2] = {0, 0};
    __asm__ volatile("ldp d0, d1, [%0]\n stp d1, d0, [%1]"
                     :
                     : "r"(m), "r"(d)
                     : "d0", "d1", "memory");
    __CPROVER_assert(d[0] == 14 && d[1] == 13, "ldp of d registers");
  }
}

// Statements that are not executed, as assemblers reject them.
void not_executed(void)
{
  uint64_t m[2] = {0, 0};
  uint64_t a;
  __asm__ volatile("ldp %0, %0, [%1]" : "=r"(a) : "r"(m) : "memory");
  __asm__ volatile("ldp x4, x4, [%0]" : : "r"(m) : "x4", "memory");
}

int main(void)
{
  interpreted();
  approximated();
  return 0;
}
