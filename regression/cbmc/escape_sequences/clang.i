int main(void)
{
  // C23 and C++11 allow universal character names below 0xa0 in literals,
  // which clang rejects in C before C23, except for $, @ and `
  __CPROVER_assert(sizeof("\u0041") == 2 && "\u0041"[0] == 'A', "\\u0041");
  __CPROVER_assert(L'\u0000' == 0 && U'\u{9f}' == 0x9f, "control characters");
  __CPROVER_assert("\u0024\u0040\u0060"[2] == '`', "$, @ and `");
  return 0;
}
