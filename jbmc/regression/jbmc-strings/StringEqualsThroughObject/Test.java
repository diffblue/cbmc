public class Test {
  private static boolean myEquals(Object a, Object b) {
    return (a == b) || (a != null && a.equals(b));
  }

  public static void main(String[] args) {
    String a = new String("abc");
    String b = new String("abc");
    assert((a == b) || (a != null && a.equals(b)));
    // The call of equals through Object needs to dispatch to String.equals.
    boolean result = myEquals(a, b);
    assert(result);
  }
}
