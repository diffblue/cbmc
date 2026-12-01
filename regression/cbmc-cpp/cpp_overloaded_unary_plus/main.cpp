struct num
{
  int v;
  int operator+() const
  {
    return v + 1;
  }
};

struct stop
{
};

int operator+(stop)
{
  return 7;
}

int main()
{
  num n{3};
  __CPROVER_assert(+n == 4, "member");
  __CPROVER_assert(+stop() == 7, "non-member");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
