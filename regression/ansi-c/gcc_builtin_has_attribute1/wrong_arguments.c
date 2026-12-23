char tagged[8] __attribute__((nonstring));

int main(void)
{
  return __builtin_has_attribute(tagged, nonstring(1));
}
