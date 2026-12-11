int main()
{
  int x, y;

  int a = x * 1999; // fails
  int b = x + y;    // fails
  int c = x - y;    // fails
  int d = -x;       // fails

  if(x >= 0 && x <= 1000)
  {
    int e = x * 1999; // passes
    int f = x + 1;    // passes
    int g = x - 1;    // passes
  }

  if(x > -100 && x < 100 && y > -100 && y < 100)
  {
    int h = x + y;     // passes
    int i = x - y;     // passes
    int j = x * y;     // passes
    int k = -x;        // passes
    int l = x + y + x; // passes
  }

  unsigned u, v;
  unsigned w = u + v; // unsigned wrap-around is not checked

  return 0;
}
