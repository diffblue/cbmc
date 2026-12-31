public class ClassOperands {
  static Object newObject() {
    return new Object();
  }

  static String[] newReferenceArray() {
    return new String[2];
  }

  static int[][] newMultiArray() {
    return new int[2][3];
  }

  static String[][] newMultiReferenceArray() {
    return new String[2][3];
  }

  static String checkcast(Object o) {
    return (String)o;
  }

  static int[] checkcastArray(Object o) {
    return (int[])o;
  }

  static boolean instanceOf(Object o) {
    return o instanceof Integer;
  }

  static Class<?> classConstant() {
    return String.class;
  }

  static Class<?> arrayClassConstant() {
    return long[][].class;
  }
}
