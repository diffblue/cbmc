// A nested function head without any type specifier or qualifier (a bare
// `identifier_declarator`, e.g. `add1(int x) { ... }`) is rejected, as it is by
// GCC: the gcc_nested_function_definition grammar deliberately does not mirror
// this `function_head` alternative.
int main(void)
{
  add1(int x)
  {
    return x + 1;
  }

  return add1(4) == 5 ? 0 : 1;
}
