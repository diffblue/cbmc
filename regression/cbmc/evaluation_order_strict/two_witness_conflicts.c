int x, y;
int *px = &x, *py = &y;
int write_x(void)
{
  x = 1;
  return 0;
}
int read_x(void)
{
  return *px;
}
int write_y(void)
{
  y = 1;
  return 0;
}
int read_y(void)
{
  return *py;
}
int first(void)
{
  return write_x() + read_x();
}
int second(void)
{
  return write_y() + read_y();
}
int main(void)
{
  first();
  second();
  return 0;
}
