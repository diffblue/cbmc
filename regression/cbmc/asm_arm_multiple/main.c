// AArch32 (A32) loads and stores of multiple registers, and push and pop.
// All assertions hold on hardware (qemu-arm, for A32 code compiled by GCC and
// Clang). CBMC proves those in interpreted(), and fails those in
// approximated(), whose statements it does not interpret.

#include <stdint.h>

uint32_t g[2] = {1, 2};

void interpreted(void)
{
  // the four address modes of ldm, with writeback
  {
    uint32_t m[8] = {10, 11, 12, 13, 14, 15, 16, 17};
    uint32_t *p = m + 4, *q = m + 4, *r = m + 4, *s = m + 4;
    uint32_t a, b, c, d, e, f, x, y;
    __asm__ volatile(
      "ldmia %[p]!, {r4, r5}\n mov %[a], r4\n mov %[b], r5\n"
      " ldmib %[q]!, {r4, r5}\n mov %[c], r4\n mov %[d], r5\n"
      " ldmda %[r]!, {r4, r5}\n mov %[e], r4\n mov %[f], r5\n"
      " ldmdb %[s]!, {r4, r5}\n mov %[x], r4\n mov %[y], r5\n"
      : [p] "+r"(p),
        [q] "+r"(q),
        [r] "+r"(r),
        [s] "+r"(s),
        [a] "=&r"(a),
        [b] "=&r"(b),
        [c] "=&r"(c),
        [d] "=&r"(d),
        [e] "=&r"(e),
        [f] "=&r"(f),
        [x] "=&r"(x),
        [y] "=&r"(y)
      :
      : "r4", "r5", "memory");
    __CPROVER_assert(a == 14 && b == 15 && p == m + 6, "ldmia");
    __CPROVER_assert(c == 15 && d == 16 && q == m + 6, "ldmib");
    __CPROVER_assert(e == 13 && f == 14 && r == m + 2, "ldmda");
    __CPROVER_assert(x == 12 && y == 13 && s == m + 2, "ldmdb");
  }

  // the four address modes of stm, without writeback
  {
    uint32_t m[8] = {0};
    __asm__ volatile(
      ".syntax unified\n"
      " mov r4, #1\n mov r5, #2\n mov r6, #3\n"
      " stmia %0, {r4, r5}\n"
      " stmib %1, {r5, r6}\n"
      " stmda %2, {r4, r6}\n"
      " stmdb %3, {r4-r6}\n"
      :
      : "r"(m), "r"(m + 2), "r"(m + 7), "r"(m + 7)
      : "r4", "r5", "r6", "memory");
    // stmia m: m[0..1] = 1, 2; stmib m + 2: m[3..4] = 2, 3;
    // stmda m + 7: m[6..7] = 1, 3; stmdb m + 7: m[4..6] = 1, 2, 3
    __CPROVER_assert(
      m[0] == 1 && m[1] == 2 && m[2] == 0 && m[3] == 2 && m[4] == 1 &&
        m[5] == 2 && m[6] == 3 && m[7] == 3,
      "stmia stmib stmda stmdb");
  }

  // the base register in the list, without writeback
  {
    uint32_t m[2] = {21, 22};
    uint32_t a, b;
    __asm__ volatile(
      ".syntax unified\n"
      " mov r4, %2\n ldm r4, {r4, r5}\n mov %0, r4\n mov %1, r5"
      : "=&r"(a), "=&r"(b)
      : "r"(m)
      : "r4", "r5", "memory");
    __CPROVER_assert(a == 21 && b == 22, "ldm into the base register");
  }
  {
    uint32_t m[2] = {0, 0};
    __asm__ volatile(
      ".syntax unified\n"
      " mov r4, %0\n mov r5, #7\n stm r4, {r4, r5}"
      :
      : "r"(m)
      : "r4", "r5", "memory");
    __CPROVER_assert(
      m[0] == (uint32_t)m && m[1] == 7, "stm of the base register");
  }

  // push and pop, register ranges, and the stack aliases
  {
    uint32_t a, b, c, d;
    __asm__ volatile(
      "mov r4, #1\n mov r5, #2\n mov r6, #3\n mov r7, #4\n"
      " push {r4-r7}\n"
      " pop {r8}\n"
      " ldmia sp!, {r9, r10}\n"
      " ldmfd sp!, {r11}\n"
      " mov %0, r8\n mov %1, r9\n mov %2, r10\n mov %3, r11\n"
      : "=r"(a), "=r"(b), "=r"(c), "=r"(d)
      :
      : "r4", "r5", "r6", "r7", "r8", "r9", "r10", "r11", "memory");
    __CPROVER_assert(a == 1 && b == 2 && c == 3 && d == 4, "push and pop");
  }
  {
    uint32_t a, b;
    __asm__ volatile(
      "mov r4, #5\n mov r5, #6\n"
      " stmdb sp!, {r4, r5}\n stmfd sp!, {r4}\n"
      " pop {r5, r6}\n pop {r4}\n"
      " mov %0, r5\n sub %1, r6, r4\n"
      : "=r"(a), "=r"(b)
      :
      : "r4", "r5", "r6", "memory");
    __CPROVER_assert(a == 5 && b == (uint32_t)(5 - 6), "stmdb and stmfd");
  }

  // conditional ldm with writeback, not executed and executed
  {
    uint32_t m[2] = {31, 32};
    uint32_t *p = m, *q = m;
    uint32_t a = 0, b = 0;
    __asm__ volatile(
      ".syntax unified\n"
      " mov r4, #0\n mov r5, #0\n"
      " cmp %4, #0\n"
      " ldmne %0!, {r4}\n"
      " ldmeq %1!, {r5}\n"
      " mov %2, r4\n mov %3, r5"
      : "+r"(p), "+r"(q), "=r"(a), "=r"(b)
      : "r"(0)
      : "r4", "r5", "cc", "memory");
    __CPROVER_assert(
      p == m && a == 0 && q == m + 1 && b == 31, "conditional ldm");
  }
}

void approximated(void)
{
  // sp used while registers are pushed: reads the pushed value
  {
    uint32_t a;
    __asm__ volatile("mov r4, #9\n push {r4}\n ldr %0, [sp]\n pop {r4}"
                     : "=r"(a)
                     :
                     : "r4", "memory");
    __CPROVER_assert(a == 9, "sp while pushed");
  }

  // a memory operand while registers are pushed, which the compiler may
  // address relative to sp (it does not for g)
  {
    __asm__ volatile(
      "push {r4}\n ldr r4, %0\n add r4, r4, #1\n str r4, %0\n"
      " pop {r4}"
      : "+m"(g[0])
      :
      : "r4", "memory");
    __CPROVER_assert(g[0] == 2, "memory operand while pushed");
  }

  // the base register in the list, with writeback
  {
    uint32_t m[2] = {0, 0};
    uint32_t *p;
    __asm__ volatile(
      ".syntax unified\n mov r5, #3\n mov r4, %1\n"
      " stm r4!, {r4, r5}\n mov %0, r4"
      : "=r"(p)
      : "r"(m)
      : "r4", "r5", "memory");
    __CPROVER_assert(
      m[1] == 3 && p == m + 2, "stm with writeback of a listed base");
  }

  // in divided syntax for Thumb-1, ldmia without ! writes back
  {
    uint32_t m[2] = {41, 42};
    uint32_t a;
    __asm__ volatile("ldmia %1, {%0}" : "=r"(a) : "r"(m) : "memory");
    __CPROVER_assert(a == 41, "ldmia in divided syntax");
  }

  // an operand reference with another register: the order is not known
  {
    uint32_t m[2] = {0, 0};
    __asm__ volatile(".syntax unified\n mov r5, #2\n stm %0, {%1, r5}"
                     :
                     : "r"(m), "r"(1)
                     : "r5", "memory");
    __CPROVER_assert(m[0] + m[1] == 3, "operand reference in a list");
  }

  // a register listed twice
  {
    uint32_t m[2] = {51, 52};
    uint32_t a;
    __asm__ volatile(".syntax unified\n ldm %1, {r4, r4}\n mov %0, r4"
                     : "=r"(a)
                     : "r"(m)
                     : "r4", "memory");
    __CPROVER_assert(a == 51, "register listed twice");
  }

  // sp in a register list
  {
    uint32_t m[2] = {0, 0};
    __asm__ volatile(".syntax unified\n mov r4, #4\n stm %0, {r4, sp}"
                     :
                     : "r"(m)
                     : "r4", "memory");
    __CPROVER_assert(m[0] == 4, "sp in a list");
  }
}

// Statements whose use of the stack is not modeled. They are not executed,
// as they would break the program.
void not_executed(void)
{
  __asm__ volatile("pop {r4}" : : : "r4");
  __asm__ volatile("push {r4}\n b 1f\n pop {r4}\n1:" : : : "r4");
}

int main(void)
{
  interpreted();
  approximated();
  return 0;
}
