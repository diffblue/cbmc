/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/


#ifndef CPROVER_ASSEMBLER_ASSEMBLER_PARSER_H
#define CPROVER_ASSEMBLER_ASSEMBLER_PARSER_H

#include <util/parser.h>

#include <list>

class assembler_parsert;
int yyassemblererror(assembler_parsert &, void *, const std::string &error);

class assembler_parsert:public parsert
{
public:
  typedef std::vector<irept> instructiont;
  std::list<instructiont> instructions;

  void add_token(const irept &irep)
  {
    if(instructions.empty())
      new_instruction();

    instructions.back().push_back(irep);
  }

  void new_instruction()
  {
    instructions.push_back(instructiont());
  }

  /// \return Whether no token of the current instruction has been read yet,
  ///   i.e., the scanner is at the start of a line or statement
  bool at_instruction_start() const
  {
    return instructions.empty() || instructions.back().empty();
  }

  /// Whether `#` starts a comment anywhere on a line, as on x86 and Power.
  /// Otherwise, `#` starts a comment only at the start of a line or
  /// statement, as on ARM and AArch64, where it elsewhere introduces an
  /// immediate operand and is returned as a token. The latter is the default
  /// as it never drops the text of an instruction.
  bool hash_comment_anywhere = false;

  /// Whether `;` starts a comment that extends to the end of the line, as in
  /// MSVC-style blocks (MASM syntax). Otherwise, `;` separates instructions,
  /// as in GNU as.
  bool semicolon_comment = false;

  explicit assembler_parsert(message_handlert &message_handler)
    : parsert(message_handler)
  {
  }

  bool parse() override;
};

#endif // CPROVER_ASSEMBLER_ASSEMBLER_PARSER_H
