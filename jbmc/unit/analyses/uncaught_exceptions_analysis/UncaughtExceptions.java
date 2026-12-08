class TestException extends RuntimeException {}

class SubException extends TestException {}

class OtherException extends RuntimeException {}

public class UncaughtExceptions {
  static int x;

  static void throws_test() {
    throw new TestException();
  }

  static void catches_its_exception() {
    try {
      throws_test();
    } catch(TestException e) {
      x = 1;
    }
  }

  static void catches_with_superclass() {
    try {
      throws_test();
    } catch(RuntimeException e) {
      x = 2;
    }
  }

  static void catches_with_subclass_only() {
    try {
      throws_test();
    } catch(SubException e) {
      x = 3;
    }
  }

  static void throws_before_try(boolean b) {
    if(b)
      throw new TestException();
    try {
      x = 4;
    } catch(TestException e) {
      x = 5;
    }
  }

  static void throws_after_try(boolean b) {
    try {
      x = 6;
    } catch(TestException e) {
      x = 7;
    }
    if(b)
      throw new TestException();
  }

  static void throws_in_handler() {
    try {
      throws_test();
    } catch(TestException e) {
      throw new OtherException();
    }
  }

  static void nested_try_blocks(boolean b) {
    try {
      try {
        if(b)
          throw new SubException();
        throws_test();
      } catch(SubException e) {
        x = 8;
      }
    } catch(TestException e) {
      x = 9;
    }
  }

  static void finally_rethrows() {
    try {
      throws_test();
    } finally {
      x = 10;
    }
  }

  static void catches_rethrown_exception() {
    try {
      finally_rethrows();
    } catch(TestException e) {
      x = 11;
    }
  }

  static void finally_catches(boolean b) {
    try {
      if(b)
        throw new OtherException();
      throws_test();
    } catch(TestException e) {
      x = 12;
    } finally {
      x = 13;
    }
  }

  static void catch_any_returns(RuntimeException e) {
    try {
      throw e;
    } finally {
      return;
    }
  }

  static void throws_parameter(RuntimeException e) {
    throw e;
  }

  static void catches_parameter(RuntimeException e) {
    try {
      throws_parameter(e);
    } catch(RuntimeException f) {
      x = 14;
    }
  }

  static void catches_one_of_two(boolean b) {
    try {
      throw b ? new TestException() : new OtherException();
    } catch(TestException e) {
      x = 15;
    }
  }

  static void rethrows_saved_exception(int n) {
    TestException saved = null;
    for(int i = 0; i < n; ++i) {
      try {
        throws_test();
      } catch(TestException e) {
        saved = e;
      }
    }
    if(saved != null)
      throw saved;
  }

  static void calls_catching_methods() {
    catches_its_exception();
    catches_with_superclass();
    catches_rethrown_exception();
  }

  static void calls_throwing_method() {
    catches_with_subclass_only();
  }

  static void catches_with_unknown_superclass() {
    try {
      throws_test();
    } catch(Exception e) {
      x = 16;
    }
  }
}
