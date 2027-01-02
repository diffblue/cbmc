// Preprocessed C input, so that no preprocessor is needed. typeof and
// thread_local are keywords in C23, while bool, true and nullptr stay
// identifiers in Visual Studio mode, as with cl /std:clatest.
typedef int bool;
bool true = 1;
int *nullptr;
thread_local int tl;
typeof(true) t = 1;

int main(void)
{
  return t == true && tl == 0 && nullptr == 0 ? 0 : 1;
}
