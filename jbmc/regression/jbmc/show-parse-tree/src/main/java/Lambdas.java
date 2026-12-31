import java.util.function.IntUnaryOperator;

public class Lambdas {
  static Runnable runnable() {
    return () -> {};
  }

  static IntUnaryOperator capturing(int y) {
    return x -> x + y;
  }
}
