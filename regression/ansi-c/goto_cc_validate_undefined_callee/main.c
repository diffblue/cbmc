// f and g are defined in another translation unit, or by the CPROVER library
int f(int);
int g(int);

int main()
{
  int (*p)(int) = g;
  return f(1) + p(2);
}
