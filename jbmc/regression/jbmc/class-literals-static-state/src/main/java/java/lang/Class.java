package java.lang;

public class Class<T> {

  private String name;
  // the length of name when the class literal was initialised
  public int cproverNameLength;

  @org.cprover.MustNotThrow
  public void cproverInitializeClassLiteral(
    String name,
    boolean isAnnotation,
    boolean isArray,
    boolean isInterface,
    boolean isSynthetic,
    boolean isLocalClass,
    boolean isMemberClass,
    boolean isEnum) {
    this.name = name;
    // the String literal holding the name must have been initialised already
    cproverNameLength = name.length();
    // a static field of another class, which must not be reset afterwards
    org.cprover.regression.ClassLiteralCounter.count[0]++;
  }

  public String getName() { return name; }

  public boolean desiredAssertionStatus() { return true; }
}
