#define CONCAT(a, b) a##b
#define CONCAT2(a, b) CONCAT(a, b)

#define STATIC_ASSERT(condition)                                               \
  int CONCAT2(some_array, __LINE__)[(condition) ? 1 : -1]

// Delimited escape sequences (C2y, C++23), which gcc and clang accept in all
// language modes: all digits up to the closing brace.
STATIC_ASSERT(sizeof("\x{41}") == 2);
STATIC_ASSERT("\x{41}"[0] == 'A');
STATIC_ASSERT(sizeof("\x{0000000041}B") == 3);
STATIC_ASSERT("\x{0000000041}B"[1] == 'B');
STATIC_ASSERT(sizeof("\o{101}2") == 3);
STATIC_ASSERT("\o{101}2"[0] == 'A');
STATIC_ASSERT("\o{101}2"[1] == '2');
STATIC_ASSERT('\x{41}' == 'A');
STATIC_ASSERT('\o{101}' == 'A');
STATIC_ASSERT(sizeof(L"\x{41}g") == 3 * sizeof(L""[0]));
STATIC_ASSERT(L"\o{777}"[0] == 0777);

// \u{...} is a universal character name with any number of digits.
STATIC_ASSERT(sizeof("\u{e9}") == 3);
STATIC_ASSERT("\u{e9}"[1] == "\u00e9"[1]);
STATIC_ASSERT(sizeof("\u{0000000000e9}") == 3);
STATIC_ASSERT(sizeof("\u{1F600}") == 5);
STATIC_ASSERT(L'\u{e9}' == 0xe9);
STATIC_ASSERT(U"\u{10FFFF}"[0] == 0x10FFFF);

// Not delimited: \U takes exactly eight digits.
STATIC_ASSERT(sizeof("\U0010FFFF") == 5);

// Hexadecimal escape sequences give code units, which may be surrogates.
STATIC_ASSERT(u"\xd800"[0] == 0xd800);
STATIC_ASSERT(u"\x{dfff}"[0] == 0xdfff);

int main(void)
{
  return 0;
}
