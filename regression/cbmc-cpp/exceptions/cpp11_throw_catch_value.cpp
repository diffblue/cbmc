// N5008 [except.throw]/3-4 + [except.handle]/1-3,15: throwing an exception
// transfers control to the matching handler, and the handler's parameter is
// initialized from the exception object -- so in
//   try { throw 42; } catch(int e) { ... }
// the handler is entered with e == 42.
// If the handler were unreachable, both `e == 42` and `e != 42` would hold
// vacuously; assertion.2 must FAIL (non-vacuity).

extern "C" void __CPROVER_assert(int, const char *);

int main()
{
  try
  {
    throw 42;
  }
  catch(int e)
  {
    __CPROVER_assert(e == 42, "handler sees the thrown value");
    __CPROVER_assert(e != 42, "WRONG must FAIL");
  }
  return 0;
}
