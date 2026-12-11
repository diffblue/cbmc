int g;

int main()
{
  __CPROVER_field_decl_global("field", (char)0);
  __CPROVER_set_field(&g, "field", 3);

  _Bool b;
  char *p = b ? (char *)&g : (char *)0;
  // The value set of p contains both NULL and g.
  char v = __CPROVER_get_field(p, "field");
  __CPROVER_assert(b ? v == 3 : v == 0, "value of g, default for NULL");
}
