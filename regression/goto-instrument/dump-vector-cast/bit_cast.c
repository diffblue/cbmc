#ifdef __GNUC__
typedef unsigned char v8qu __attribute__((vector_size(8)));

unsigned long long round_trip(unsigned long long x)
{
  v8qu c = __builtin_bit_cast(v8qu, x);
  return __builtin_bit_cast(unsigned long long, c);
}
#endif

int main()
{
#ifdef __GNUC__
  unsigned long long x;
  __CPROVER_assert(round_trip(x) == x, "bit casts keep the bits");
#endif
  return 0;
}
