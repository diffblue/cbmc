public class CharArrayString {

  public static void check(int n)
  {
    if(n < 1 || n > 3)
      return;
    char[] a = new char[n];
    String s = new String(a);
    assert(s.length() != 2);
  }

}
