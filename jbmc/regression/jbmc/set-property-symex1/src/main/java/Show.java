// --show-properties lists the assertions that symbolic execution may add
// together with those of the goto program.
public class Show
{
  static int f(int n)
  {
    return n == 0 ? 0 : 1 + f(n - 1);
  }

  static native void g();

  public static void h()
  {
    int a = 0;
    for(int i = 0; i < 10; i++)
      a++;
    g();
    assert f(3) == 3;
  }
}
