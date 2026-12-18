// C++14 [lex.icon] and [lex.fcon]: digit separators
static_assert(1'000'000 == 1000000, "decimal");
static_assert(0x1'0000'0000L == 0x100000000L, "hexadecimal");
static_assert(0b1'0 == 2, "binary");
static_assert(0'1'7 == 15, "octal");
static_assert(1'0.2'5e0'1 == 102.5, "floating");
static_assert('1' + 1'0 == 59, "character literal");

int main()
{
}
