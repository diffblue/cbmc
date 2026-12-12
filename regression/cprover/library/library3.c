typedef __CPROVER_size_t size_t;
char *fgets(char *, int, void *);
size_t strcspn(const char *, const char *);
void *bsearch(
  const void *,
  const void *,
  size_t,
  size_t,
  int (*)(const void *, const void *));

struct plan
{
  const char *name;
  int limit;
};

int compare(const void *key, const void *element);

int main()
{
  char buf[256];
  if(fgets(buf, sizeof(buf), 0) == 0)
    buf[0] = 0;

  buf[strcspn(buf, "\n")] = 0; // safe

  static const struct plan plans[] = {{"basic", 10}, {"pro", 100}};
  const struct plan *p = bsearch(buf, plans, 2, sizeof(plans[0]), compare);
  int limit = p != 0 ? p->limit : 0; // safe

  return limit;
}
