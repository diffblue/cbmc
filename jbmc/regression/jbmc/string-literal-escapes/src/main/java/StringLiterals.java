public class StringLiterals {
  static String escapes() {
    return "\b\t\n\f\r\"'\\";
  }

  static String questionMarks() {
    return "??=";
  }

  static String controlCharacters() {
    return "\u0000" + "1\u0001\u0007\u000b\u001b\u007f\u0085";
  }

  static String beyondAscii() {
    return "\u00e9\u20ac\uffff";
  }

  static String beyondBmp() {
    return "\ud83d\ude00";
  }

  static String unpairedSurrogate() {
    return "\ud800a";
  }
}
