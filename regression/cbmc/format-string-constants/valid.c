int main(void)
{
  // "caf\u00e9" in UTF-8
  const char *utf8 = "caf\xc3\xa9";
  // control characters (U+0001, an escape sequence that would reset a
  // terminal's colours, U+007F, U+0085) and a noncharacter (U+FFFE), all
  // well-formed UTF-8
  const char *control = "\x01\x1b[0m\x7f\xc2\x85\xef\xbf\xbe";
  // characters that C string literals write as escape sequences, and a digit
  // that follows a NUL
  const char *special =
    "\"\\\n\t\0"
    "1";
  return 0;
}
