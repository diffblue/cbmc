// The fields of a struct expression that is assigned to a struct read
// the values from before the assignment.
struct pair
{
  int a, b;
};

int main(void)
{
  struct pair s = {1, 2};
  s = (struct pair){s.b, s.a};
  __CPROVER_assert(s.a == 2 && s.b == 1, "swapped");

  float _Complex b = 3.0f - 1.0fi;
  float _Complex c = 5.0f + 5.0fi;
  c = c / b;
  __CPROVER_assert(__real__ c == 1.0f, "real part of the quotient");
  __CPROVER_assert(__imag__ c == 2.0f, "imaginary part of the quotient");
  return 0;
}
