void f(int);

void a(int x)
{
  f(x);
}

void b(void)
{
  int should_be_sliced_away;
}

int main()
{
  int x;
  if(x > 0)
    a(x);
  else
    b();
  return 0;
}
