/*******************************************************************\

Module: Unit tests for split_asm_template

Author: Michael Tautschnig

\*******************************************************************/

#include <assembler/asm_operands.h>
#include <assembler/asm_template.h>
#include <testing-utils/use_catch.h>

static asm_syntaxt x86_like_syntax()
{
  asm_syntaxt syntax;
  syntax.line_comments = {"#"};
  syntax.prefixes = {"lock", "rep"};
  return syntax;
}

TEST_CASE("split_asm_template", "[core][assembler][asm_template]")
{
  const asm_syntaxt syntax = x86_like_syntax();
  std::vector<asm_instructiont> instructions;
  std::string error;

  SECTION("labels, prefixes, comments, and separators")
  {
    REQUIRE(split_asm_template(
      "1: lock; xaddl $1, (%rax) # comment\n\tjnz 1b",
      syntax,
      nullptr,
      instructions,
      error));
    REQUIRE(instructions.size() == 3);

    // the label and the prefix form a statement of their own
    REQUIRE(instructions[0].labels == std::vector<std::string>{"1"});
    REQUIRE(instructions[0].prefixes == std::vector<std::string>{"lock"});
    REQUIRE(instructions[0].mnemonic.empty());

    REQUIRE(instructions[1].mnemonic == "xaddl");
    REQUIRE(instructions[1].operands.size() == 2);
    REQUIRE(instructions[1].operands[0][0].is_punctuation('$'));

    REQUIRE(instructions[2].mnemonic == "jnz");
    REQUIRE(instructions[2].operands.size() == 1);
    const asm_tokent &target = instructions[2].operands[0][0];
    REQUIRE(target.kind == asm_tokent::kindt::LOCAL_LABEL);
    REQUIRE(target.backward);
  }

  SECTION("operand references")
  {
    asm_operandst operands;
    operands.operands.resize(2);
    operands.operands[1].name = "value";

    REQUIRE(split_asm_template(
      "movl %k[value], %0", syntax, &operands, instructions, error));
    REQUIRE(instructions.size() == 1);
    REQUIRE(instructions[0].operands.size() == 2);

    const asm_tokent &named = instructions[0].operands[0][0];
    REQUIRE(named.kind == asm_tokent::kindt::OPERAND);
    REQUIRE(named.index == 1);
    REQUIRE(named.modifier == "k");

    const asm_tokent &numbered = instructions[0].operands[1][0];
    REQUIRE(numbered.kind == asm_tokent::kindt::OPERAND);
    REQUIRE(numbered.index == 0);
    REQUIRE(numbered.modifier.empty());
  }

  SECTION("references to operands that do not exist")
  {
    asm_operandst operands;
    operands.operands.resize(1);
    REQUIRE_FALSE(split_asm_template(
      "movl %1, %0", syntax, &operands, instructions, error));
    REQUIRE_FALSE(error.empty());
  }

  SECTION("references to C labels")
  {
    asm_operandst operands;
    operands.operands.resize(1);
    operands.labels = {"main::1::done"};
    operands.label_names = {"done"};

    REQUIRE(split_asm_template(
      "jz %l1\n\tjmp %l[done]", syntax, &operands, instructions, error));
    REQUIRE(instructions.size() == 2);
    for(const auto &instruction : instructions)
    {
      REQUIRE(instruction.operands.size() == 1);
      const asm_tokent &label = instruction.operands[0][0];
      REQUIRE(label.kind == asm_tokent::kindt::C_LABEL);
      REQUIRE(label.index == 0);
    }

    // labels are numbered after the operands
    REQUIRE_FALSE(
      split_asm_template("jmp %l0", syntax, &operands, instructions, error));
  }

  SECTION("local labels")
  {
    REQUIRE(split_asm_template(
      "1: jmp 1f\n1: jnz 1b\n0: jmp 0b", syntax, nullptr, instructions, error));
    REQUIRE(instructions.size() == 3);

    REQUIRE(instructions[0].labels == std::vector<std::string>{"1"});
    const asm_tokent &forward = instructions[0].operands[0][0];
    REQUIRE(forward.kind == asm_tokent::kindt::LOCAL_LABEL);
    REQUIRE(forward.text == "1");
    REQUIRE_FALSE(forward.backward);

    const asm_tokent &backward = instructions[1].operands[0][0];
    REQUIRE(backward.kind == asm_tokent::kindt::LOCAL_LABEL);
    REQUIRE(backward.text == "1");
    REQUIRE(backward.backward);

    // 0b is a reference to the local label 0, not a binary number
    const asm_tokent &zero = instructions[2].operands[0][0];
    REQUIRE(zero.kind == asm_tokent::kindt::LOCAL_LABEL);
    REQUIRE(zero.text == "0");
    REQUIRE(zero.backward);
  }

  SECTION("%= and modifiers")
  {
    asm_operandst operands;
    operands.operands.resize(2);

    REQUIRE(split_asm_template(
      "addl $%n1, %0\n\t.long %=", syntax, &operands, instructions, error));
    REQUIRE(instructions.size() == 2);

    const asm_token_listt &immediate = instructions[0].operands[0];
    REQUIRE(immediate.size() == 2);
    REQUIRE(immediate[0].is_punctuation('$'));
    REQUIRE(immediate[1].kind == asm_tokent::kindt::OPERAND);
    REQUIRE(immediate[1].index == 1);
    REQUIRE(immediate[1].modifier == "n");

    // a number unique to the instance of the statement
    REQUIRE(instructions[1].mnemonic == ".long");
    REQUIRE(instructions[1].operands[0][0].kind == asm_tokent::kindt::NUMBER);
  }

  SECTION("numbers as GAS reads them")
  {
    REQUIRE(split_asm_template(
      "movl $010, %eax; movl $0x1F, %eax; movl $0b101, %eax; movl $10, %eax",
      syntax,
      nullptr,
      instructions,
      error));
    REQUIRE(instructions.size() == 4);
    const mp_integer expected[] = {8, 31, 5, 10};
    for(std::size_t i = 0; i < 4; ++i)
    {
      const asm_token_listt &immediate = instructions[i].operands[0];
      REQUIRE(immediate.size() == 2);
      REQUIRE(immediate[1].kind == asm_tokent::kindt::NUMBER);
      REQUIRE(immediate[1].number == expected[i]);
    }

    // 8 is not an octal digit
    REQUIRE_FALSE(split_asm_template(
      "movl $08, %eax", syntax, nullptr, instructions, error));
  }

  SECTION("basic assembly: % is not special")
  {
    REQUIRE(
      split_asm_template("incl %eax", syntax, nullptr, instructions, error));
    REQUIRE(instructions.size() == 1);
    REQUIRE(instructions[0].operands.size() == 1);
    REQUIRE(instructions[0].operands[0][0].is_punctuation('%'));
  }
}
