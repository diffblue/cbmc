#define CONCAT(a, b) a##b
#define CONCAT2(a, b) CONCAT(a, b)

#define STATIC_ASSERT(condition)                                               \
  int CONCAT2(some_array, __LINE__)[(condition) ? 1 : -1]

// character literals such as are of type int in C
STATIC_ASSERT(sizeof('a')==sizeof(int));

STATIC_ASSERT('\n' == 10);
STATIC_ASSERT('\0' == 0);
STATIC_ASSERT('\1' == 1);
STATIC_ASSERT('\144' == 100);
STATIC_ASSERT('\xff' == (char)0xff);

// wide ones

STATIC_ASSERT(L'\xff'==255);
STATIC_ASSERT(L'a'=='a');

#if !defined(_WIN32) && !defined(__CYGWIN__)
STATIC_ASSERT(L'\x12345678'==0x12345678L);
#endif

// u and U ones have the types char16_t and char32_t, which are uint_least16_t
// and uint_least32_t (C11 6.4.4.4p9)
STATIC_ASSERT(sizeof(u'a') == 2);
STATIC_ASSERT(sizeof(U'a') == 4);
STATIC_ASSERT(u'\xffff' > 0);
STATIC_ASSERT(U'\xffffffff' > 0);

int main()
{
}
