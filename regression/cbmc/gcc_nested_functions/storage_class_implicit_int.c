// A storage class with implicit int (a `declaration_qualifier_list
// identifier_declarator` head, e.g. `static g(void) { ... }`) is not accepted
// for nested functions: this `function_head` alternative is deliberately not
// mirrored in gcc_nested_function_definition, as GCC rejects storage classes
// other than `auto` on nested functions.
int main(void)
{
  static g(void)
  {
    return 7;
  }

  return g() == 7 ? 0 : 1;
}
