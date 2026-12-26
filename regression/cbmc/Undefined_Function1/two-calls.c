// f and k have no body. Under --paths lifo, the branch makes two paths, each
// of which calls f twice.
void f(int *p);
int k(void);

int g;

int main(void)
{
  int c;
  if(c)
    g = k();
  f(&g);
  f(&g);
  __CPROVER_assert(g == 0, "g is 0");
  return 0;
}
