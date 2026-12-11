char *strncpy(char *, const char *, __CPROVER_size_t);
__CPROVER_size_t fread(void *, __CPROVER_size_t, __CPROVER_size_t, void *);
__CPROVER_size_t
fwrite(const void *, __CPROVER_size_t, __CPROVER_size_t, void *);

int main()
{
  char buf[8];
  strncpy(buf, "abc", 8); // fits
  strncpy(buf, "abc", 9); // does not fit
  fread(buf, 1, 8, 0);    // fits
  fread(buf, 2, 8, 0);    // does not fit
  fwrite(buf, 1, 8, 0);   // fits
  fwrite(buf, 1, 9, 0);   // reads too much
  return 0;
}
