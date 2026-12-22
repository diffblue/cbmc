__CPROVER_size_t strlen(const char *);

int main()
{
  const char *s = "foo";
  strlen(s);     // safe
  strlen(0);     // unsafe
}
