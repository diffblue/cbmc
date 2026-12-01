// as Catch2's makeGenerators
template <typename T>
struct as
{
};

template <typename T, typename... Gs>
int make(T &&, Gs &&...)
{
  return 1;
}

template <typename T, typename U, typename... Gs>
int make(as<T>, U &&, Gs &&...)
{
  return 2;
}

int main()
{
  __CPROVER_assert(make(as<int>(), 1) == 2, "one more argument");
  __CPROVER_assert(make(as<int>(), "a", "b") == 2, "two more arguments");
  __CPROVER_assert(make(1, 2) == 1, "no as");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
