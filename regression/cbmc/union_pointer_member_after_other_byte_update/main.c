struct handle
{
  void (**functions)(void);
  _Bool owns;
};

union storage
{
  struct handle value;
};

int calls;

void done(void)
{
}

void call(void);

// call is address-taken: a call through a pointer of its type may target it
void (*const targets[])(void) = {done, call};

void call(void)
{
  ++calls;
  void (*functions[1])(void) = {done};
  union storage s;
  s.value = (struct handle){functions, 0};
  // writes the byte of owns only
  s.value.owns = 1;
  __CPROVER_assert(s.value.owns, "owns written");
  // reads the bytes of functions, which that write did not change
  __CPROVER_assert(s.value.functions == functions, "functions unchanged");
  s.value.functions[0]();
}

int main()
{
  call();
  __CPROVER_assert(calls == 1, "call runs once");
  __CPROVER_assert(0, "WRONG (must FAIL)");
  return 0;
}
