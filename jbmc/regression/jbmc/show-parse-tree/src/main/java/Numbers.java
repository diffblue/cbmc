public class Numbers {
  static int branch(int x) {
    if(x > 3)
      x++;
    return x;
  }

  static int wideIncrement(int x) {
    x += 200;
    return x;
  }

  static int
  manyLocals(int a0, int a1, int a2, int a3, int a4, int a5, int a6, int a7,
             int a8, int a9, int a10) {
    return a10;
  }
}
