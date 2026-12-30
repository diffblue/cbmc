#include <assert.h>

// String splicing separates escape sequences from the digits that follow them
// (CBMC's front-end takes all decimal digits after a backslash as one octal
// escape sequence) and question marks from each other (no trigraphs).
const char *nul_digit =
  "a\0"
  "1";
const char *nul_eight =
  "\0"
  "8";
const char *octal_digit =
  "\001"
  "2";
const char *high_digit =
  "\377"
  "7";
const char *control = "\001\002\033[0m\177";
const char *high = "\351\377\200 caf\303\251";
const char *hex_hex_digit =
  "\x1"
  "f";
const char *trigraphs =
  "?"
  "?=?"
  "?/?"
  "?'?"
  "?(?"
  "?)?"
  "?!?"
  "?<?"
  "?>?"
  "?-?"
  "??";
const char *escapes = "\"\\\a\b\f\n\r\t\v'";
char tilde = '~';

static int same(const char *s, const unsigned char *expected, unsigned long n)
{
  for(unsigned long i = 0; i < n; ++i)
  {
    if((unsigned char)s[i] != expected[i])
      return 0;
  }
  return 1;
}

int main()
{
  const unsigned char nul_digit_bytes[] = {'a', 0, '1', 0};
  assert(same(nul_digit, nul_digit_bytes, sizeof(nul_digit_bytes)));
  const unsigned char nul_eight_bytes[] = {0, '8', 0};
  assert(same(nul_eight, nul_eight_bytes, sizeof(nul_eight_bytes)));
  const unsigned char octal_digit_bytes[] = {1, '2', 0};
  assert(same(octal_digit, octal_digit_bytes, sizeof(octal_digit_bytes)));
  const unsigned char high_digit_bytes[] = {255, '7', 0};
  assert(same(high_digit, high_digit_bytes, sizeof(high_digit_bytes)));
  const unsigned char control_bytes[] = {1, 2, 27, '[', '0', 'm', 127, 0};
  assert(same(control, control_bytes, sizeof(control_bytes)));
  const unsigned char high_bytes[] = {
    0xe9, 0xff, 0x80, ' ', 'c', 'a', 'f', 0xc3, 0xa9, 0};
  assert(same(high, high_bytes, sizeof(high_bytes)));
  const unsigned char hex_hex_digit_bytes[] = {1, 'f', 0};
  assert(same(hex_hex_digit, hex_hex_digit_bytes, sizeof(hex_hex_digit_bytes)));
  const unsigned char trigraphs_bytes[] = {
    '?', '?', '=', '?', '?', '/', '?', '?', '\'', '?', '?',
    '(', '?', '?', ')', '?', '?', '!', '?', '?',  '<', '?',
    '?', '>', '?', '?', '-', '?', '?', '?', 0};
  assert(same(trigraphs, trigraphs_bytes, sizeof(trigraphs_bytes)));
  const unsigned char escapes_bytes[] = {
    '"', '\\', 7, 8, 12, 10, 13, 9, 11, '\'', 0};
  assert(same(escapes, escapes_bytes, sizeof(escapes_bytes)));
  assert(tilde == 126);
  return 0;
}
