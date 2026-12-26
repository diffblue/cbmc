// __CPROVER__start, the entry point that CBMC generates, is hidden. Symex does
// not create its frame via a function call, so its terminal function-return
// event must take the hidden flag from the entry point itself.
int main()
{
  return 0;
}
