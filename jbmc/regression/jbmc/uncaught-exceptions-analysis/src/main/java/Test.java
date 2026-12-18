class MyException extends RuntimeException {}

class SubException extends MyException {}

class OtherException extends RuntimeException {}

public class Test {
  static void throwsMy() {
    throw new MyException();
  }

  // No exception leaves these methods

  static void catchesOwn() {
    try {
      throwsMy();
    } catch(MyException e) {
    }
  }

  static void catchesWithSuperclass() {
    try {
      throwsMy();
    } catch(RuntimeException e) {
    }
  }

  static void catchesWithException() {
    try {
      throwsMy();
    } catch(Exception e) {
    }
  }

  static void catchesWithThrowable() {
    try {
      throwsMy();
    } catch(Throwable e) {
    }
  }

  static void catchesRethrown() {
    try {
      finallyRethrows();
    } catch(MyException e) {
    }
  }

  static void finallyReturns() {
    try {
      throwsMy();
    } finally {
      return;
    }
  }

  // An exception may leave these methods

  static void finallyRethrows() {
    int i = 0;
    try {
      throwsMy();
    } finally {
      ++i;
    }
  }

  static void throwsBeforeTry(boolean b) {
    if(b)
      throw new MyException();
    try {
      throwsMy();
    } catch(MyException e) {
    }
  }

  static void throwsAfterTry(boolean b) {
    try {
      throwsMy();
    } catch(MyException e) {
    }
    if(b)
      throw new MyException();
  }

  static void catchesSubclassOnly() {
    try {
      throwsMy();
    } catch(SubException e) {
    }
  }

  static void throwsInHandler() {
    try {
      throwsMy();
    } catch(MyException e) {
      throw new OtherException();
    }
  }

  static void throwsOneOfTwo(boolean b) {
    // JBMC types the stack slot of the operand of athrow as MyException
    try {
      throw b ? new MyException() : new OtherException();
    } catch(MyException e) {
    }
  }

  static void throwsParameter(RuntimeException e) {
    try {
      throw e;
    } catch(OtherException f) {
    }
  }

  static void rethrowsSaved(boolean b) {
    MyException saved = null;
    try {
      throwsMy();
    } catch(MyException e) {
      saved = e;
    }
    if(b)
      throw saved;
  }

  // Callers

  static void callsCatching() {
    try {
      catchesOwn();
      catchesWithSuperclass();
      catchesWithException();
      catchesWithThrowable();
      catchesRethrown();
      finallyReturns();
    } catch(Throwable t) {
      assert false; // unreachable
    }
  }

  static void callsFinallyRethrows() {
    try {
      finallyRethrows();
    } catch(MyException e) {
      assert false; // reachable
    }
  }

  static void callsThrowsBeforeTry(boolean b) {
    try {
      throwsBeforeTry(b);
    } catch(MyException e) {
      assert false; // reachable
    }
  }

  static void callsThrowsAfterTry(boolean b) {
    try {
      throwsAfterTry(b);
    } catch(MyException e) {
      assert false; // reachable
    }
  }

  static void callsCatchesSubclassOnly() {
    try {
      catchesSubclassOnly();
    } catch(MyException e) {
      assert false; // reachable
    }
  }

  static void callsThrowsInHandler() {
    try {
      throwsInHandler();
    } catch(OtherException e) {
      assert false; // reachable
    }
  }

  static void callsThrowsOneOfTwo(boolean b) {
    try {
      throwsOneOfTwo(b);
    } catch(OtherException e) {
      assert false; // reachable
    }
  }

  static void callsThrowsParameter() {
    try {
      throwsParameter(new MyException());
    } catch(MyException e) {
      assert false; // reachable
    }
  }

  static void callsRethrowsSaved(boolean b) {
    try {
      rethrowsSaved(b);
    } catch(MyException e) {
      assert false; // reachable
    }
  }

  public static void check(int choice, boolean b) {
    switch(choice) {
    case 0:
      callsCatching();
      break;
    case 1:
      callsFinallyRethrows();
      break;
    case 2:
      callsThrowsBeforeTry(b);
      break;
    case 3:
      callsThrowsAfterTry(b);
      break;
    case 4:
      callsCatchesSubclassOnly();
      break;
    case 5:
      callsThrowsInHandler();
      break;
    case 6:
      callsThrowsOneOfTwo(b);
      break;
    case 7:
      callsThrowsParameter();
      break;
    default:
      callsRethrowsSaved(b);
    }
  }
}
