/*******************************************************************\

Module: Escape Sequences of C Literals

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// Escape sequences of C string and character literals

#ifndef CPROVER_UTIL_UNESCAPE_STRING_H
#define CPROVER_UTIL_UNESCAPE_STRING_H

#include <cstddef>
#include <string>
#include <vector>

/// The choices of unescape_string and unescape_wide_string where gcc, clang
/// and Visual Studio differ. The defaults are gcc's.
struct unescape_optionst
{
  /// Decode the delimited escape sequences `\x{...}`, `\o{...}` and
  /// `\u{...}` of C2y and C++23, which gcc and clang accept in all language
  /// modes, and reject `\o` and `\N` without a following `{`, as they do.
  /// Otherwise `\o` and `\N` are unknown escape sequences, as with Visual
  /// Studio's C compiler.
  bool delimited_escapes = true;

  /// Reject an octal or hexadecimal escape sequence whose value does not fit
  /// in a code unit, as clang and Visual Studio do, rather than keep its
  /// low-order bits, as gcc does (with a warning).
  bool reject_out_of_range = false;

  /// Reject a universal character name from 0x110000 to 0x7fffffff, as clang
  /// and Visual Studio do, rather than accept it, as gcc does (with a
  /// warning). All of them reject larger ones.
  bool reject_beyond_unicode = false;

  /// Reject a universal character name below 0xa0 other than `$`, `@` and
  /// `` ` `` (C11 6.4.3p2), as clang does in C before C23, rather than
  /// accept it, as gcc does (with a pedantic warning before C23). C23
  /// 6.4.3p2 and C++11 ([lex.charset]/2) allow such names in literals.
  /// clang also rejects them in C++98 and C++03, which from_config does not
  /// follow: CBMC's default C++ standard is C++98 on hosts other than
  /// Windows, while clang++ defaults to C++17.
  bool reject_universal_characters_below_a0 = false;

  /// Reject source characters that are no valid UTF-8 (RFC 3629) in a
  /// literal whose code units have fewer than 16 bits, as clang does in u8
  /// string literals, rather than keep their bytes, as gcc does there and
  /// both do in ordinary string literals. from_config does not set this.
  /// Literals with wider code units always reject them.
  bool reject_invalid_utf8 = false;

  /// \param cpp: whether the literal is C++ rather than C
  /// \return the options that follow the language flavour
  ///   config.ansi_c.mode and, in C, the standard config.ansi_c.c_standard,
  ///   with gcc's choices for flavours other than clang and Visual Studio
  static unescape_optionst from_config(bool cpp);
};

/// Replaces the escape sequences in \p src, the text of a C string or
/// character literal between its quotes, by the characters they stand
/// for (C11 6.4.4.4, 6.4.3). An octal escape sequence has one to three
/// octal digits, so `\1234` is `\123` followed by `4`. A hexadecimal
/// escape sequence takes all hexadecimal digits that follow `\x`. A
/// universal character name, `\u` with four or `\U` with eight
/// hexadecimal digits, becomes its UTF-8 encoding. Unless
/// \p options says otherwise, `\x{...}`, `\o{...}` and `\u{...}` take all
/// digits up to the `}`. A backslash followed by a character that starts no
/// escape sequence becomes that character, as gcc and cl turn `\%` into `%`
/// and gcc and clang turn `\8` into `8`.
/// An octal or hexadecimal escape sequence whose value does not fit in a
/// char keeps its low-order bits, unless \p options says to reject it.
/// \p src must not end with a backslash that escapes nothing.
/// \param src: the text of the literal
/// \param options: the choices where compilers differ
/// \throws invalid_input_exceptiont if an escape sequence is invalid: no
///   hexadecimal digit follows a `\x`, fewer than four (eight) follow a `\u`
///   (`\U`), a delimited escape sequence is empty or lacks its `}`, a
///   universal character name is a surrogate or too large, or, depending
///   on \p options, a value does not fit in a char, a universal character
///   name is below 0xa0 or a source character is no valid UTF-8; also for
///   named universal characters `\N{...}`, which are not supported
std::string
unescape_string(const std::string &src, const unescape_optionst &options = {});

/// As unescape_string, but for a literal whose code units have
/// \p unit_width bits, each of which becomes one char32_t. For a width of
/// 32 bits, they are UTF-32, for 16 to 31 bits UTF-16, and for fewer bits
/// UTF-8, as with unescape_string. In UTF-16 and UTF-32, the characters of
/// \p src outside escape sequences must be UTF-8, the encoding that gcc and
/// clang assume for source files. A source character and a universal
/// character name become their code units, a code point above 0xffff thus
/// a surrogate pair in UTF-16, and an octal or hexadecimal escape sequence
/// becomes one code unit.
/// \param src: the text of the literal
/// \param unit_width: the width in bits of the literal's code units, at
///   most 32: an octal or hexadecimal escape sequence keeps the low-order
///   \p unit_width bits of its value, or is rejected if the value does not
///   fit and \p options says so
/// \param options: the choices where compilers differ
/// \throws invalid_input_exceptiont as unescape_string does, and also for
///   source characters that are no valid UTF-8 and for code points above
///   0x10ffff in UTF-16
std::basic_string<char32_t> unescape_wide_string(
  const std::string &src,
  std::size_t unit_width = 32,
  const unescape_optionst &options = {});

/// As unescape_wide_string, but gives the code units of each character
/// separately: of each source character, a UTF-8 sequence, and of each
/// escape sequence. In UTF-8 (\p unit_width less than 16), the bytes of a
/// source character that are no valid UTF-8 are characters each.
/// \param src: the text of the literal
/// \param unit_width: the width in bits of the literal's code units, at
///   most 32
/// \param options: the choices where compilers differ
/// \return the code units of each character
/// \throws invalid_input_exceptiont as unescape_wide_string does
std::vector<std::basic_string<char32_t>> unescape_characters(
  const std::string &src,
  std::size_t unit_width,
  const unescape_optionst &options);

/// \return the value of the hexadecimal number in the first \p digits
///   characters of \p hex, or in fewer if \p hex ends earlier
unsigned hex_to_unsigned(const char *hex, std::size_t digits);

/// \return the value of the octal number in the first \p digits
///   characters of \p octal, or in fewer if \p octal ends earlier
unsigned octal_to_unsigned(const char *octal, std::size_t digits);

#endif // CPROVER_UTIL_UNESCAPE_STRING_H
