int main()
{
  int x;

  int a = 1 << 31; // fails: shifts a 1 into the sign bit
  int b = x / 2;   // cannot overflow
  int c = -5;      // cannot overflow
  int d = x << 1;  // fails: x may be negative or too large

  return 0;
}
