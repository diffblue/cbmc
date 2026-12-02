// `throw;' in a catch(...) after a nested handler exited, handlers in a loop,
// and an exception rethrown out of a nested handler.
#include <exception>

struct A
{
  int code;
};
struct B
{
  int code;
};

static int which(std::exception_ptr p)
{
  try
  {
    std::rethrow_exception(p);
  }
  catch(A &a)
  {
    return a.code;
  }
  catch(B &b)
  {
    return -b.code;
  }
  catch(...)
  {
    return -100;
  }
  return 0;
}

static int rethrow_after_nested()
{
  try
  {
    try
    {
      throw A{1};
    }
    catch(...)
    {
      try
      {
        throw B{2};
      }
      catch(B &)
      {
      }
      throw;
    }
  }
  catch(A &a)
  {
    return a.code;
  }
  catch(B &b)
  {
    return -b.code;
  }
  return 0;
}

static int handlers_in_a_loop()
{
  int sum = 0;
  for(int i = 0; i < 2; ++i)
  {
    try
    {
      throw A{i + 1};
    }
    catch(A &)
    {
      try
      {
        throw B{10};
      }
      catch(B &)
      {
      }
      sum += which(std::current_exception());
    }
  }
  return sum;
}

int main()
{
  __CPROVER_assert(rethrow_after_nested() == 1, "throw; rethrows A");
  __CPROVER_assert(!std::current_exception(), "no exception is handled");
  __CPROVER_assert(handlers_in_a_loop() == 3, "handlers in a loop");
  std::exception_ptr inner, outer;
  try
  {
    throw A{5};
  }
  catch(A &)
  {
    try
    {
      try
      {
        throw B{3};
      }
      catch(B &)
      {
        throw;
      }
    }
    catch(B &)
    {
      inner = std::current_exception();
    }
    outer = std::current_exception();
  }
  __CPROVER_assert(which(inner) == -3, "the rethrown exception");
  __CPROVER_assert(which(outer) == 5, "the outer exception again");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
