// ISO 9899:2011 F.8.5: the initializers of objects with static storage
// duration are evaluated during translation, also arithmetic on complex
// numbers
static _Complex double w = (1.0 + 2.0i) * 2.0;
static _Complex float quarter = 1.0 / 4.0;

int main()
{
  __CPROVER_assert(__real__ w == 2.0 && __imag__ w == 4.0, "w");
  __CPROVER_assert(__real__ quarter == 0.25f, "quarter");
  return 0;
}
