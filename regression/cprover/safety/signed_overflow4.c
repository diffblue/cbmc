int main()
{
  int x, y;

  // an operand is checked under the conditions under which it is evaluated
  int a = x > 0 && x < 100 ? x * 1000 : 0;       // passes
  int b = x < 100 && x > -100 && x * 1000 > 0;   // passes
  int c = x >= 100 || x <= -100 || x * 1000 > 0; // passes
  int d = y > 0 && x / y > 0;                    // passes
  int e = x > 0 ? 0 : x * 1000;                  // fails

  return 0;
}
