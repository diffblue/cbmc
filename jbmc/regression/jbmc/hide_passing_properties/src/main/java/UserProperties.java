public class UserProperties {
  public static int check(int x, int[] a) {
    int y = x > 0 && x < 10 ? 2 * x : 0;
    assert y >= 0;
    assert y < 20;
    if(a != null && a.length > 1)
      return a[1];
    return y;
  }
}
