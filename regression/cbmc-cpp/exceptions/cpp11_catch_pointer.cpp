// N5008 [except.handle]/3: a handler `catch(T *)` matches a thrown pointer to
// T.  Its caught type is a genuine pointer type, not a reference.
//
// Non-vacuous: assertion.2 must FAIL.

extern "C" void __CPROVER_assert(int, const char *);

int main()
{
  int v = 7;
  int r = 0;
  try
  {
    // The throwing path is not taken (v >= 0), so control falls through
    // normally; the `catch(int *)` handler below is still type-checked.
    if(v < 0)
      throw &v;
    r = v;
  }
  catch(int *p)
  {
    r = *p;
  }
  __CPROVER_assert(
    r == 7, "catch(int *) handler type-checks; normal path runs");
  __CPROVER_assert(r != 7, "WRONG must FAIL");
  return 0;
}
