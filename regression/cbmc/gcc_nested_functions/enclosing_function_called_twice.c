// The enclosing function is called twice, each time passing a pointer to a
// nested function that uses its parameter.
void sort(int *a, int n, int (*cmp)(int, int))
{
  for(int i = 0; i < n; ++i)
    for(int j = 0; j + 1 < n - i; ++j)
      if(cmp(a[j], a[j + 1]) > 0)
      {
        int t = a[j];
        a[j] = a[j + 1];
        a[j + 1] = t;
      }
}

void sort_by(int *a, int n, int descending)
{
  int cmp(int l, int r)
  {
    return descending ? r - l : l - r;
  }

  sort(a, n, cmp);
}

int main(void)
{
  int a[3] = {2, 1, 3};
  sort_by(a, 3, 0);
  __CPROVER_assert(a[0] == 1 && a[1] == 2 && a[2] == 3, "ascending");
  sort_by(a, 3, 1);
  __CPROVER_assert(a[0] == 3 && a[1] == 2 && a[2] == 1, "descending");
  return 0;
}
