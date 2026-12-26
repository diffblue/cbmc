// Symbolic execution adds the unwinding assertion of the loop in f when it
// stops unwinding it; the results name it java::Loop.f:()V.unwind.0.
public class Loop
{
  public static void f()
  {
    int x = 0;
    for(int i = 0; i < 10; i++)
      x++;
    assert x == 10;
  }
}
