float __builtin_nansf(const char *);
int __issignalingf(float);

int main()
{
  float f = __builtin_nansf("");
  __CPROVER_assert(__CPROVER_isnanf(f), "__builtin_nansf returns a NaN");
  __CPROVER_assert(__issignalingf(f), "the NaN is signalling");
  __CPROVER_assert(!__CPROVER_signf(f), "the NaN is positive");
  union
  {
    float f;
    unsigned int i;
  } u;
  u.f = __builtin_nansf("0x123");
  __CPROVER_assert(u.i == 0x7F800123u, "the payload is 0x123");
  return 0;
}
