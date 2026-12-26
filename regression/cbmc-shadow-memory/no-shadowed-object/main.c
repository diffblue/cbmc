int main()
{
  // Only a global field: no object has shadow memory for it, since there are
  // no global or dynamically allocated objects.
  __CPROVER_field_decl_global("field", (char)0);

  char x;
  // A set through a pointer to a local is ignored.
  __CPROVER_set_field(&x, "field", 3);
  __CPROVER_assert(__CPROVER_get_field(&x, "field") == 0, "local: default");

  char *p = (char *)0x1000;
  __CPROVER_assert(
    __CPROVER_get_field(p, "field") == 0, "integer address: default");
}
