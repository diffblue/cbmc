void *malloc(__CPROVER_size_t);
char *strcpy(char *, const char *);
void *memcpy(void *, const void *, __CPROVER_size_t);
int sprintf(char *, const char *, ...);
int snprintf(char *, __CPROVER_size_t, const char *, ...);
char *fgets(char *, int, void *);
int main()
{
  char buf[8];
  char big[20];
  char *h = malloc(4);
  big[19] = 0;
  strcpy(buf, "abc");               // ok
  strcpy(buf, "abcdefgh");          // overflow
  strcpy(buf, big);                 // big may be too long
  memcpy(h, buf, 5);                // overflow
  memcpy(h, buf, 4);                // ok
  sprintf(buf, "x=%s", "abcdefgh"); // overflow
  sprintf(buf, "x=%s", "ab");       // ok
  snprintf(buf, 9, "x");            // overflow
  snprintf(buf, 8, "x");            // ok
  fgets(buf, 9, 0);                 // overflow
  return 0;
}
