int b = 0;

int f(void)
{
  b = 1;
  return 0;
}

int main(void)
{
  // cbmc calls f first; a compiler may divide by b before f sets it
  int r = 10 / b + f();
  return r;
}
