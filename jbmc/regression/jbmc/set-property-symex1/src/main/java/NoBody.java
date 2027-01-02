// g is native, so jbmc has no body for it.  Symbolic execution adds the
// assertion that the call in f reaches no body; the results name it
// java::NoBody.f:()V.no-body.java::NoBody.g:(I)I.
public class NoBody
{
  static native int g(int x);

  public static void f()
  {
    int r = g(1);
    assert r == 1;
  }
}
