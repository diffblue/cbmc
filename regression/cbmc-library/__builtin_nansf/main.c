float __builtin_nansf(const char *);
int __issignalingf(float);

int main()
{
  // A call with a string literal as argument is evaluated during
  // translation; these are evaluated by the library model.
  const char *empty = "";
  const char *payload = "0x123";
  float f = __builtin_nansf(empty);
  __CPROVER_assert(__CPROVER_isnanf(f), "__builtin_nansf returns a NaN");
  __CPROVER_assert(__issignalingf(f), "the NaN is signalling");
  __CPROVER_assert(!__CPROVER_signf(f), "the NaN is positive");
  union
  {
    float f;
    unsigned int i;
  } u;
  u.f = __builtin_nansf(payload);
  __CPROVER_assert(u.i == 0x7F800123u, "the payload is 0x123");
  return 0;
}
