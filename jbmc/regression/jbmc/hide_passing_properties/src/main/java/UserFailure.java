public class UserFailure {
  public static int check(int x) {
    assert x != 3;
    int y = x > 0 && x < 10 ? 2 * x : 0;
    assert y < 20;
    return y;
  }
}
