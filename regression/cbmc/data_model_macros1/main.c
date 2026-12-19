// --32 selects i386 on x86_64; the macros of x86_64 must not remain
#if defined(__i386__) && defined(__x86_64__)
#  error "__i386__ and __x86_64__ are both defined"
#endif
#if defined(__i386__) && (defined(_LP64) || defined(__LP64__))
#  error "_LP64 is defined for i386"
#endif

int main()
{
#ifdef __i386__
  __CPROVER_assert(sizeof(void *) == 4, "i386 has 32-bit pointers");
#endif
#ifdef __x86_64__
  __CPROVER_assert(sizeof(void *) == 8, "x86_64 has 64-bit pointers");
#endif
#if defined(_LP64) || defined(__LP64__)
  __CPROVER_assert(sizeof(int) == 4, "_LP64 implies 32-bit int");
  __CPROVER_assert(sizeof(long) == 8, "_LP64 implies 64-bit long");
  __CPROVER_assert(sizeof(void *) == 8, "_LP64 implies 64-bit pointers");
#endif
}
