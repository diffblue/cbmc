// Preprocessed input, so that Visual Studio mode (--winx64) is used on every
// host. C23 made alignas, alignof, bool, constexpr, false, nullptr and true
// keywords, but Visual Studio (cl 19.51 with /std:clatest) treats them as
// identifiers in C, while typeof and thread_local are keywords.
typedef int bool;
bool true = 1;
bool false = 0;
int alignas = 2;
int alignof = 3;
int constexpr = 4;
int *nullptr = 0;

thread_local int tl = 5;
typeof(constexpr) t = 6;

int main(void)
{
  __CPROVER_assert(true == 1 && false == 0, "bool, true, false");
  __CPROVER_assert(alignas + alignof + constexpr == 9, "alignas, alignof");
  __CPROVER_assert(nullptr == 0, "nullptr");
  __CPROVER_assert(tl == 5 && t == 6, "thread_local, typeof");
  return 0;
}
