int main()
{
  char *p = 0;
  char c = p[3]; // NULL plus an offset is still a null pointer dereference
  return 0;
}
