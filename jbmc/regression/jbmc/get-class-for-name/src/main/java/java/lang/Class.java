package java.lang;

// A minimal model of java.lang.Class with unique Class objects per name, which
// provides cproverGetClassObject for JBMC's implementation of getClass.
public class Class<T> {
  private String name;
  private boolean cproverIsEnum;
  private Class<?> cproverNextClass;

  // Class literals that JBMC initialises in __CPROVER_initialize
  private static final Class<?>[] literals = new Class<?>[1];
  // Class objects created by forName or cproverGetClassObject
  private static final Class<?>[] others = new Class<?>[1];

  public String getName() { return name; }
  public boolean isEnum() { return cproverIsEnum; }
  public boolean desiredAssertionStatus() { return true; }

  // Find the Class object for name in the list starting at head, if any
  private static Class<?> find(Class<?> head, String name) {
    for (Class<?> c = head; c != null; c = c.cproverNextClass)
      if (name.equals(c.name))
        return c;
    return null;
  }

  // Return the Class object for name in others, adding fresh if there is
  // none. With --java-threading, this is atomic, so that two threads cannot
  // both find that there is no Class object for name and add one each.
  // Only the class literals, which JBMC creates before running the program,
  // are searched outside the atomic section. Within the atomic section, no
  // objects are created, no static methods called and no static fields
  // accessed, as these run JBMC's static initializer wrappers, which use
  // atomic sections themselves, and atomic sections cannot be nested.
  private static Class<?> findOrAddOther(
    Class<?>[] others, String name, Class<?> fresh) {
    org.cprover.CProver.atomicBegin();
    Class<?> c = others[0];
    while (c != null && !name.equals(c.name))
      c = c.cproverNextClass;
    if (c == null) {
      c = fresh;
      c.cproverNextClass = others[0];
      others[0] = c;
    }
    org.cprover.CProver.atomicEnd();
    return c;
  }

  public static Class<?> forName(String name) {
    Class<?> c = find(literals[0], name);
    if (c != null)
      return c;
    Class<?> fresh = new Class<>();
    fresh.name = name;
    return findOrAddOther(others, name, fresh);
  }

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
    this.cproverIsEnum = isEnum;
    cproverNextClass = literals[0];
    literals[0] = this;
  }

  @org.cprover.MustNotThrow
  private static Class<?> cproverGetClassObject(
    String name,
    boolean isAnnotation,
    boolean isArray,
    boolean isInterface,
    boolean isSynthetic,
    boolean isLocalClass,
    boolean isMemberClass,
    boolean isEnum) {
    Class<?> fresh = new Class<>();
    fresh.name = name;
    Class<?> c = findOrAddOther(others, name, fresh);
    c.cproverIsEnum = isEnum;
    return c;
  }
}
