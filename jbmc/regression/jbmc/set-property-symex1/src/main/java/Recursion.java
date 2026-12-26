// Symbolic execution adds the recursion unwinding assertion of f when it stops
// unwinding the recursion; the results name it java::Recursion.f:(I)I.recursion.
public class Recursion
{
  static int f(int n)
  {
    if(n == 0)
      return 0;
    return 1 + f(n - 1);
  }

  public static void g()
  {
    int r = f(5);
    assert r == 5;
  }
}
