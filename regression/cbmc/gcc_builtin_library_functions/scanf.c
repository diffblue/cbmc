int main()
{
  int x;
  __builtin_scanf("%d", &x);
  // the format is the only parameter that is not variadic
  __builtin_scanf("");
  return 0;
}
