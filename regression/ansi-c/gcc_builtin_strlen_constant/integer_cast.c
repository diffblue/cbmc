// A cast of the literal through an integer need not yield a pointer to the
// literal; GCC rejects this assertion as not constant, too.
_Static_assert(__builtin_strlen((char *)(unsigned short)"abcd") == 4, "");

int main()
{
  return 0;
}
