// The statements of a taken __if_exists are compiled.
int present = 1;
int main()
{
  int r = 0;
  __if_exists(present)
  {
    r = undeclared_variable;
  }
  return r;
}
