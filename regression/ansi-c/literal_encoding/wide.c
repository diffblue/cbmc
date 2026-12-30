#define CONCAT(a, b) a##b
#define CONCAT2(a, b) CONCAT(a, b)

#define STATIC_ASSERT(condition)                                               \
  int CONCAT2(some_array, __LINE__)[(condition) ? 1 : -1]

// Wide string literals hold the code points of the characters of the UTF-8
// source, in UTF-16 (u) or UTF-32 (U, and L where wchar_t has 32 bits).
STATIC_ASSERT(sizeof(L"é") == 2 * sizeof(L""[0]));
STATIC_ASSERT(L"é"[0] == 0xe9);
STATIC_ASSERT(sizeof(u"é") == 2 * sizeof(u""[0]));
STATIC_ASSERT(u"é"[0] == 0xe9);
STATIC_ASSERT(sizeof(U"é") == 2 * sizeof(U""[0]));
STATIC_ASSERT(U"é"[0] == 0xe9);
STATIC_ASSERT(u"€"[0] == 0x20ac);

// Outside the Basic Multilingual Plane, UTF-16 needs a surrogate pair.
STATIC_ASSERT(sizeof(u"😀") == 3 * sizeof(u""[0]));
STATIC_ASSERT(u"😀"[0] == 0xd83d);
STATIC_ASSERT(u"😀"[1] == 0xde00);
STATIC_ASSERT(sizeof(u"\U0001F600") == 3 * sizeof(u""[0]));
STATIC_ASSERT(u"\U0001F600"[1] == 0xde00);
STATIC_ASSERT(sizeof(u"\u{1F600}") == 3 * sizeof(u""[0]));
STATIC_ASSERT(sizeof(U"😀") == 2 * sizeof(U""[0]));
STATIC_ASSERT(U"😀"[0] == 0x1F600);

// Character constants with one character.
STATIC_ASSERT(L'é' == 0xe9);
STATIC_ASSERT(u'é' == 0xe9);
STATIC_ASSERT(U'é' == 0xe9);
STATIC_ASSERT(u'€' == 0x20ac);
STATIC_ASSERT(U'😀' == 0x1F600);

#if !defined(_WIN32) && !defined(__CYGWIN__)
// wchar_t has 32 bits
STATIC_ASSERT(sizeof(L"😀") == 2 * sizeof(L""[0]));
STATIC_ASSERT(L"😀"[0] == 0x1F600);
STATIC_ASSERT(L'😀' == 0x1F600);
#endif

// If one string literal of a concatenation has a prefix, all of them are
// treated as having it (C11 6.4.5p5).
STATIC_ASSERT(
  sizeof(L"a"
         "é") == 3 * sizeof(L""[0]));
STATIC_ASSERT(
  (L"a"
   "é")[1] == 0xe9);
STATIC_ASSERT(
  ("a"
   L"é")[1] == 0xe9);
STATIC_ASSERT(
  (L"a"
   "\x100")[1] == 0x100);
STATIC_ASSERT(
  (L"a"
   "\xff")[1] == 0xff);
STATIC_ASSERT(
  sizeof(u""
         "😀") == 3 * sizeof(u""[0]));

int main(void)
{
  return 0;
}
