/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "builtin_factory.h"

#include <util/config.h>
#include <util/prefix.h>
#include <util/string_utils.h>
#include <util/symbol_table.h>

#include "ansi_c_internal_additions.h"
#include "ansi_c_parser.h"
#include "ansi_c_typecheck.h"

#include <sstream>
#include <unordered_map>

/// Maps " name(" to the first line of a header that contains it
using header_indext = std::unordered_map<std::string, std::string>;

/// Index the lines of \p header_file by the strings " name(" they contain,
/// for each identifier `name` that follows a space and precedes '('. Comment
/// lines are left out, and for each such string the first line wins.
/// \param header_file: the text of a header
/// \return a map from " name(" to the (stripped) line
static header_indext index_header(const char *header_file)
{
  header_indext index;
  std::istringstream hdr(header_file);
  std::string line;
  while(std::getline(hdr, line))
  {
    line = strip_string(line);
    if(has_prefix(line, "//"))
      continue;

    for(std::size_t paren = line.find('('); paren != std::string::npos;
        paren = line.find('(', paren + 1))
    {
      const std::size_t space = line.rfind(' ', paren);
      if(space != std::string::npos)
        index.emplace(line.substr(space, paren + 1 - space), line);
    }
  }

  return index;
}

/// Find the first line of \p header_file that is not a comment and contains
/// \p pattern, which is " name(" for an identifier `name`, and write it to
/// \p out.
/// \return true if there is such a line
static bool find_pattern(
  const std::string &pattern,
  const char *header_file,
  std::ostream &out)
{
  // builtin_factory looks up each built-in that a translation unit uses, of
  // which there may be thousands, in several headers with thousands of lines
  static std::unordered_map<const char *, header_indext> indices;

  auto entry = indices.find(header_file);
  if(entry == indices.end())
    entry = indices.emplace(header_file, index_header(header_file)).first;

  const auto line = entry->second.find(pattern);
  if(line == entry->second.end())
    return false;

  out << line->second;
  return true;
}

/// The internal additions (see \ref ansi_c_internal_additions), parsed and
/// type checked. The declarations of built-ins use their types.
struct parsed_internal_additionst
{
  /// The text of the internal additions and the configuration that their
  /// type checking depends on
  std::string key;
  /// The symbols that the internal additions declare
  symbol_tablet symbol_table;
  /// The file scope of the parser after the internal additions, with their
  /// typedef names and tags
  ansi_c_parsert::scopet root_scope;
  /// The position of the parser at the end of the internal additions
  irep_idt file;
  unsigned line_no = 0;
};

/// Set the options of \p ansi_c_parser for parsing built-in declarations.
static void configure_parser(ansi_c_parsert &ansi_c_parser)
{
  ansi_c_parser.for_has_scope = config.ansi_c.for_has_scope;
  ansi_c_parser.ts_18661_3_Floatn_types = config.ansi_c.ts_18661_3_Floatn_types;
  ansi_c_parser.__float128_is_keyword = config.ansi_c.__float128_is_keyword;
  ansi_c_parser.float16_type = config.ansi_c.float16_type;
  ansi_c_parser.bf16_type = config.ansi_c.bf16_type;
  ansi_c_parser.fp16_type = config.ansi_c.fp16_type;
  ansi_c_parser.cpp98 = false; // it's not C++
  ansi_c_parser.cpp11 = false; // it's not C++
  ansi_c_parser.c17 = false;   // we do C11 for now
  ansi_c_parser.c23 = false;   // we do C11 for now
  ansi_c_parser.mode = config.ansi_c.mode;
}

/// Parse and type check the internal additions for the current
/// configuration, or reuse the result of an earlier call with the same
/// internal additions and configuration. Headers such as GCC's arm_neon.h
/// use thousands of built-ins, and processing the internal additions takes
/// much longer than processing the declaration of one built-in.
/// \param support_float16_type: passed to \ref ansi_c_internal_additions
/// \param message_handler: for errors in the internal additions
/// \return the parsed internal additions, or nullptr on error
static const parsed_internal_additionst *parsed_internal_additions(
  bool support_float16_type,
  message_handlert &message_handler)
{
  static parsed_internal_additionst cache;

  std::string code;
  ansi_c_internal_additions(code, support_float16_type);

  // The internal additions end with the type widths, signedness, alignment,
  // architecture and operating system (ansi_c_architecture_strings), which
  // the types of the symbols depend on; they also depend on the settings of
  // configure_parser.
  std::string key = code;
  key += std::to_string(static_cast<int>(config.ansi_c.mode)) + ' ' +
         std::to_string(config.ansi_c.for_has_scope) + ' ' +
         std::to_string(config.ansi_c.ts_18661_3_Floatn_types) + ' ' +
         std::to_string(config.ansi_c.__float128_is_keyword) + ' ' +
         std::to_string(config.ansi_c.float16_type) + ' ' +
         std::to_string(config.ansi_c.bf16_type) + ' ' +
         std::to_string(config.ansi_c.fp16_type);
  if(key == cache.key)
    return &cache;

  std::istringstream in(code);

  ansi_c_parsert ansi_c_parser{message_handler};
  ansi_c_parser.set_file(ID_built_in);
  ansi_c_parser.in = &in;
  configure_parser(ansi_c_parser);

  ansi_c_scanner_init(ansi_c_parser);

  if(ansi_c_parser.parse())
    return nullptr;

  parsed_internal_additionst additions;
  if(ansi_c_typecheck(
       ansi_c_parser.parse_tree,
       additions.symbol_table,
       "", // module
       message_handler))
  {
    return nullptr;
  }

  additions.root_scope = ansi_c_parser.root_scope();
  additions.file = ansi_c_parser.get_file();
  additions.line_no = ansi_c_parser.get_line_no();
  additions.key = std::move(key);
  cache = std::move(additions);

  return &cache;
}

/// Parse and type check the declaration of built-in \p identifier in \p s,
/// in the context of the internal additions, and add its symbol to
/// \p symbol_table.
/// \return true on error
static bool convert(
  const irep_idt &identifier,
  const std::ostringstream &s,
  bool support_float16_type,
  symbol_table_baset &symbol_table,
  message_handlert &message_handler)
{
  const parsed_internal_additionst *additions =
    parsed_internal_additions(support_float16_type, message_handler);
  if(additions == nullptr)
    return true;

  std::istringstream in(s.str());

  // continue where the internal additions end, so that the declaration has
  // the same source location as when parsing both together
  ansi_c_parsert ansi_c_parser{message_handler};
  ansi_c_parser.set_file(additions->file);
  ansi_c_parser.set_line_no(additions->line_no);
  ansi_c_parser.in=&in;
  configure_parser(ansi_c_parser);
  ansi_c_parser.root_scope() = additions->root_scope;

  ansi_c_scanner_init(ansi_c_parser);

  if(ansi_c_parser.parse())
    return true;

  // the type checker expects the symbols of the internal additions in the
  // symbol table that it adds to
  symbol_tablet new_symbol_table = additions->symbol_table;

  // this is recursive -- builtin_factory is called
  // from the typechecker
  if(ansi_c_typecheck(
       ansi_c_parser.parse_tree,
       new_symbol_table,
       "", // module
       message_handler))
  {
    return true;
  }

  // we should now have a new symbol
  symbol_tablet::symbolst::const_iterator s_it=
    new_symbol_table.symbols.find(identifier);

  if(s_it==new_symbol_table.symbols.end())
  {
    messaget message(message_handler);
    message.error() << "failed to produce built-in symbol '" << identifier
                    << '\'' << messaget::eom;
    return true;
  }

  // copy the new symbol
  symbol_table.add(s_it->second);

  return false;
}

//! Check whether given identifier is a compiler built-in.
//! If so, add declaration to symbol table.
//! \return 'true' on error
bool builtin_factory(
  const irep_idt &identifier,
  bool support_float16_type,
  symbol_table_baset &symbol_table,
  message_handlert &mh)
{
  // we search for "space" "identifier" "("
  const std::string pattern=' '+id2string(identifier)+'(';

  std::ostringstream s;

  // our own extensions
  if(find_pattern(pattern, cprover_builtin_headers, s))
    return convert(identifier, s, support_float16_type, symbol_table, mh);

  // this is Visual C/C++ only
  if(config.ansi_c.os==configt::ansi_ct::ost::OS_WIN)
  {
    if(find_pattern(pattern, windows_builtin_headers, s))
      return convert(identifier, s, support_float16_type, symbol_table, mh);
  }

  // ARM stuff
  if(config.ansi_c.mode==configt::ansi_ct::flavourt::ARM)
  {
    if(find_pattern(pattern, arm_builtin_headers, s))
      return convert(identifier, s, support_float16_type, symbol_table, mh);
  }

  // CW stuff
  if(config.ansi_c.mode==configt::ansi_ct::flavourt::CODEWARRIOR)
  {
    if(find_pattern(pattern, cw_builtin_headers, s))
      return convert(identifier, s, support_float16_type, symbol_table, mh);
  }

  // GCC junk stuff, also for CLANG and ARM
  if(
    config.ansi_c.mode == configt::ansi_ct::flavourt::GCC ||
    config.ansi_c.mode == configt::ansi_ct::flavourt::CLANG ||
    config.ansi_c.mode == configt::ansi_ct::flavourt::ARM)
  {
    if(find_pattern(pattern, gcc_builtin_headers_generic, s))
      return convert(identifier, s, support_float16_type, symbol_table, mh);

    if(find_pattern(pattern, gcc_builtin_headers_math, s))
      return convert(identifier, s, support_float16_type, symbol_table, mh);

    if(find_pattern(pattern, gcc_builtin_headers_mem_string, s))
      return convert(identifier, s, support_float16_type, symbol_table, mh);

    if(find_pattern(pattern, gcc_builtin_headers_omp, s))
      return convert(identifier, s, support_float16_type, symbol_table, mh);

    if(find_pattern(pattern, gcc_builtin_headers_tm, s))
      return convert(identifier, s, support_float16_type, symbol_table, mh);

    if(find_pattern(pattern, gcc_builtin_headers_ubsan, s))
      return convert(identifier, s, support_float16_type, symbol_table, mh);

    if(find_pattern(pattern, clang_builtin_headers, s))
      return convert(identifier, s, support_float16_type, symbol_table, mh);

    if(config.ansi_c.arch=="i386" ||
       config.ansi_c.arch=="x86_64" ||
       config.ansi_c.arch=="x32")
    {
      if(find_pattern(pattern, gcc_builtin_headers_ia32, s))
        return convert(identifier, s, support_float16_type, symbol_table, mh);

      if(find_pattern(pattern, gcc_builtin_headers_ia32_2, s))
        return convert(identifier, s, support_float16_type, symbol_table, mh);

      if(find_pattern(pattern, gcc_builtin_headers_ia32_3, s))
        return convert(identifier, s, support_float16_type, symbol_table, mh);

      if(find_pattern(pattern, gcc_builtin_headers_ia32_4, s))
        return convert(identifier, s, support_float16_type, symbol_table, mh);

      if(find_pattern(pattern, gcc_builtin_headers_ia32_5, s))
        return convert(identifier, s, support_float16_type, symbol_table, mh);

      if(find_pattern(pattern, gcc_builtin_headers_ia32_6, s))
        return convert(identifier, s, support_float16_type, symbol_table, mh);

      if(find_pattern(pattern, gcc_builtin_headers_ia32_7, s))
        return convert(identifier, s, support_float16_type, symbol_table, mh);

      if(find_pattern(pattern, gcc_builtin_headers_ia32_8, s))
        return convert(identifier, s, support_float16_type, symbol_table, mh);

      if(find_pattern(pattern, gcc_builtin_headers_ia32_9, s))
        return convert(identifier, s, support_float16_type, symbol_table, mh);
    }
    else if(config.ansi_c.arch=="arm64" ||
            config.ansi_c.arch=="armel" ||
            config.ansi_c.arch=="armhf" ||
            config.ansi_c.arch=="arm")
    {
      if(find_pattern(pattern, gcc_builtin_headers_arm, s))
        return convert(identifier, s, support_float16_type, symbol_table, mh);
    }
    else if(config.ansi_c.arch=="mips64el" ||
            config.ansi_c.arch=="mipsn32el" ||
            config.ansi_c.arch=="mipsel" ||
            config.ansi_c.arch=="mips64" ||
            config.ansi_c.arch=="mipsn32" ||
            config.ansi_c.arch=="mips")
    {
      if(find_pattern(pattern, gcc_builtin_headers_mips, s))
        return convert(identifier, s, support_float16_type, symbol_table, mh);
    }
    else if(config.ansi_c.arch=="powerpc" ||
            config.ansi_c.arch=="ppc64" ||
            config.ansi_c.arch=="ppc64le")
    {
      if(find_pattern(pattern, gcc_builtin_headers_power, s))
        return convert(identifier, s, support_float16_type, symbol_table, mh);
    }
  }

  return true;
}
