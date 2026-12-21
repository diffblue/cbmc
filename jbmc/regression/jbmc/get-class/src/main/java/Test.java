import org.cprover.CProver;

public class Test {
  static class A {
    int x;

    A(int x) {
      this.x = x;
    }

    @Override
    public boolean equals(Object o) {
      // a common idiom, which requires Class objects to be unique
      if(o == null || getClass() != o.getClass())
        return false;
      return x == ((A)o).x;
    }
  }

  static class B extends A {
    B(int x) {
      super(x);
    }
  }

  // no class literal of C appears in this program
  static class C {
  }

  static abstract class Abs {
  }

  interface I {
  }


  public static void sameClass(int i) {
    A a1 = new A(i);
    A a2 = new A(i);
    assert a1.getClass() == a2.getClass();
    assert a1.equals(a2);
  }

  public static void classLiteral() {
    A a = new A(1);
    assert a.getClass() == A.class;
    assert a.getClass() != B.class;
  }

  public static void differentClass(int i) {
    A a = new A(i);
    B b = new B(i);
    assert a.getClass() != b.getClass();
    assert !a.equals(b);
  }

  public static void noClassLiteral() {
    Object c1 = new C();
    Object c2 = new C();
    assert c1.getClass() == c2.getClass();
    assert c1.getClass().getName().equals("Test$C");
  }

  // JBMC's object factory creates objects of the declared type of a nondet
  // parameter, also if that is an abstract class or an interface (which the
  // JVM would never do), so that their class is the declared type
  public static void nondetConcrete(A a) {
    if(a == null)
      return;
    assert a.getClass() == a.getClass();
    assert a.getClass() == A.class;
  }

  public static void nondetAbstract(Abs a) {
    if(a == null)
      return;
    assert a.getClass() == a.getClass();
    assert a.getClass() == Abs.class;
  }

  public static void nondetInterface(I i) {
    if(i == null)
      return;
    assert i.getClass() == i.getClass();
    assert i.getClass() == I.class;
  }

  public static void objectReceiver() {
    Object o = new Object();
    assert o.getClass() == Object.class;
    assert new Object().getClass() == o.getClass();
    assert new A(1).getClass() != o.getClass();
    assert o.getClass().getName().equals("java.lang.Object");
  }

  public static void nondetObject(Object o) {
    if(o == null)
      return;
    assert o.getClass() == o.getClass();
  }

  public static void array() {
    String[] a = new String[0];
    assert a.getClass() == a.getClass();
    assert a.getClass() == String[].class;
  }

  static Class<?> fromOtherThread;

  // With --java-threading, the thread that obtains the Class object of a
  // class whose class literal the program does not refer to must not
  // initialise it while another thread uses it.
  public static void twoThreads() {
    CProver.startThread(333);
    fromOtherThread = new C().getClass();
    CProver.endThread(333);
    Class<?> c = new C().getClass();
    assert c.getName() != null;
    assert fromOtherThread == null || fromOtherThread == c;
  }

  public static void mustFail(int i) {
    A a = new A(i);
    B b = new B(i);
    assert a.getClass() == b.getClass();
  }
}
