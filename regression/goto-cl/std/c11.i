// Preprocessed C input, so that no preprocessor is needed. _Static_assert is
// a keyword in C11; thread_local and typeof are identifiers before C23 in
// Visual Studio mode, as with cl /std:c11 and /std:c17.
_Static_assert(sizeof(int) >= 2, "_Static_assert");
int thread_local;
int typeof;

int main(void)
{
  return thread_local + typeof;
}
