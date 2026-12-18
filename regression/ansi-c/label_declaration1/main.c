typedef int T;

int main(int argc, char **argv)
{
  (void)argv;
  if(argc > 1)
    goto l1;

  // C23 6.8.2: labels may precede declarations
l1:
  int x = argc;
l2:
  static int s;
l3:
  typedef int U;
l4:
  U u = x;
l5:
  T t = u;
l6:
  _Static_assert(1, "static assertion");
l7:
l8:
  const int c = t;
l9:
  struct tag
  {
    int a;
  } st = {c};
#ifdef __GNUC__
  // as in GCC, an attribute between a label and a declaration belongs to the
  // label
l10:
  __attribute__((unused)) int y = st.a;
#endif

  switch(argc)
  {
  case 1:
    int z = s;
    (void)z;
#ifndef _MSC_VER
    // C23 6.8.2: labels may appear at the end of a compound statement (Visual
    // Studio permits this only with /std:clatest)
  default:
#endif
  }

#ifndef _MSC_VER
  switch(argc)
  {
#  ifdef __GNUC__
  case 2 ... 3:
#  endif
  }

  {
    goto l12;
  l11:
  l12:
  }

  {
  T:
  }
#endif

  return x;
}
