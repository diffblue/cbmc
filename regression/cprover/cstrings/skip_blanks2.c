struct ctx
{
  const char *captured;
};

const char *skip_blanks(const struct ctx *c)
{
  const char *s = c->captured;
  while(*s == ' ')
    s++;
  return s;
}

int main()
{
  char buffer[16];
  buffer[15] = 0;
  struct ctx c = {buffer};
  skip_blanks(&c); // the loop stays within buffer
  return 0;
}
