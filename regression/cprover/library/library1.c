typedef __CPROVER_size_t size_t;
char *getenv(const char *);
int snprintf(char *, size_t, const char *, ...);
size_t strlen(const char *);
char *strchr(const char *, int);

int main()
{
  const char *e = getenv("X");
  if(e == 0)
    e = "";

  char data[64];
  snprintf(data, sizeof(data), "%s", e);

  size_t n = strlen(data); // data is a string, thanks to snprintf

  char *p = strchr(data, '=');
  if(p != 0)
    return *p; // safe

  char *q = strchr(data, ':');
  return *q; // strchr may return NULL

  return 0;
}
