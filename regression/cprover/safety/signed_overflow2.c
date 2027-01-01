int main()
{
  int x, y, d;

  int r1 = x / y; // fails: INT_MIN / -1

  if(y != -1 && y != 0)
    r1 = x / y; // passes

  if(x >= 0 && d >= 0 && d < 32)
    r1 = x << d; // fails: may shift out non-zero bits

  if(x >= 0 && x < 256 && d >= 0 && d < 8)
    r1 = x << d; // passes

  r1 = x % y; // fails: INT_MIN % -1

  if(y != -1 && y != 0)
    r1 = x % y; // passes

  return 0;
}
