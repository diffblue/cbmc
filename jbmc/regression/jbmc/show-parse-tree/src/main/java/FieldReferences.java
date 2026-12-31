public class FieldReferences {
  int instanceField;
  static String[] staticField;

  void instanceField() {
    instanceField = instanceField + 1;
  }

  static void staticField() {
    staticField = staticField;
  }

  static void fieldOfOtherClass() {
    System.out.println();
  }
}
