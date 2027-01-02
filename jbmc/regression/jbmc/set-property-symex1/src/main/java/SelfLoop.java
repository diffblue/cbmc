// Symbolic execution replaces the loop `while(b);` by an assumption (unless
// --no-self-loops-to-assumptions is given), so it adds no unwinding assertion
// for it.
public class SelfLoop
{
  public static void f(boolean b)
  {
    while(b)
      ;
    assert !b;
  }
}
