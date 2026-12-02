// std::current_exception() after a nested handler has exited.
#include <exception>

struct outer_error
{
  int code;
};
struct inner_error
{
  int code;
};

int main()
{
  std::exception_ptr p;
  try
  {
    throw outer_error{1};
  }
  catch(outer_error &)
  {
    try
    {
      throw inner_error{2};
    }
    catch(inner_error &)
    {
    }
    p = std::current_exception();
  }
  int which = 0;
  try
  {
    std::rethrow_exception(p);
  }
  catch(outer_error &e)
  {
    which = e.code;
  }
  catch(inner_error &e)
  {
    which = -e.code;
  }
  catch(...)
  {
    which = -100;
  }
  __CPROVER_assert(which == 1, "current_exception is the outer exception");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
