// The condition of a for statement may be a declaration.
int f(int i)
{
  return 3 - i;
}

int log_[8];
int n_log = 0;
void note(int v)
{
  log_[n_log++] = v;
}

struct A
{
  int val;
  A(int i) : val(i)
  {
    note(1);
  }
  ~A()
  {
    note(2);
  }
  operator bool() const
  {
    return val != 0;
  }
};

template <class T>
T sum_down(T n)
{
  T s = 0;
  for(T i = 0; T x = n - i; ++i)
    s += x;
  return s;
}

int main()
{
  int sum = 0;
  int iterations = 0;
  for(int i = 0; int x = f(i); ++i)
  {
    sum += x;
    ++iterations;
  }
  __CPROVER_assert(iterations == 3, "loop runs while x != 0");
  __CPROVER_assert(sum == 6, "sum of 3 + 2 + 1");

  int n = 0;
  for(int j = 0; bool b = j < 2; ++j)
  {
    if(b)
      ++n;
  }
  __CPROVER_assert(n == 2, "bool condition declaration");

  // a continue statement runs the increment
  int c = 0;
  for(int i = 0; int x = f(i); ++i)
  {
    for(int j = 0; j < 2; ++j)
    {
      if(j == 0)
        continue;
      c += 10;
    }
    switch(x)
    {
    case 2:
      continue;
    default:
      c += 1;
    }
    c += 100;
  }
  __CPROVER_assert(c == 232, "continue runs the increment");

  // the increment may name the variable
  int steps = 0;
  for(int i = 0; int x = 4 - i; i += x / 2 + 1)
    ++steps;
  __CPROVER_assert(steps == 2, "increment names the variable");

  // [stmt.while]/2: the variable is created and destroyed in each iteration,
  // and break destroys it
  for(int i = 1; A a = i; i = 0)
    note(3);
  __CPROVER_assert(
    n_log == 5 && log_[0] == 1 && log_[1] == 3 && log_[3] == 1 &&
      log_[2] == 2 && log_[4] == 2,
    "created and destroyed in each iteration");
  for(int i = 1; A a = i; ++i)
    break;
  __CPROVER_assert(n_log == 7 && log_[6] == 2, "break destroys the variable");

  __CPROVER_assert(sum_down(3) == 6, "in a function template");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
