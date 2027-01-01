#ifdef __GNUC__
typedef unsigned char v8qu __attribute__((vector_size(8)));
typedef unsigned short v4hu __attribute__((vector_size(8)));

unsigned long long round_trip(unsigned long long x)
{
  v8qu c = (v8qu)x;
  v4hu h = (v4hu)c;
  return (unsigned long long)h;
}
#endif

int main()
{
#ifdef __GNUC__
  unsigned long long x;
  __CPROVER_assert(round_trip(x) == x, "casts keep the bits");
#endif
  return 0;
}
