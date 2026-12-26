unsigned long nondet_unsigned_long();

int main()
{
  char buffer[16];
  unsigned long n = nondet_unsigned_long();
  unsigned long sum = 0;

  // reading buffer[16] needs 17 iterations
  for(unsigned long k = 0; k < n; k++)
    sum += buffer[k]; // array bounds: fails

  return 0;
}
