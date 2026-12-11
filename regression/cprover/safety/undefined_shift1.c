int main()
{
  int x, d;
  unsigned u;

  int r1 = x >> d;  // fails: d may be negative or too large
  int r2 = u << 32; // fails: shift distance too large
  int r3 = x << 1;  // fails: x may be negative

  if(d >= 0 && d < 32)
    u = u >> d; // passes

  if(x >= 0 && x < 100)
    x = x << 2; // passes

  return 0;
}
