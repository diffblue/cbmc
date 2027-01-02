int f(float x);

int main()
{
  // the definition reads the bits of 1.0f as an int
  __CPROVER_assert(f(1.0f) == 0x3f800001, "f(1.0f) == 0x3f800001");
  return 0;
}
