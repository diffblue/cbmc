int g;
int main()
{
  int x = 0;
  int *local = &x;
  int *global = &g;
  int *null = 0;
  int *offset = local + 1;
  int *either;
  if(x)
    either = local;
  else
    either = global;
  *local = 1;
  return x;
}
