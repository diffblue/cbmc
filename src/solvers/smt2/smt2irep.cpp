/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "smt2irep.h"

#include <util/message.h>

#include <stack>

#include "smt2_tokenizer.h"

class smt2irept:public smt2_tokenizert
{
public:
  smt2irept(std::istream &_in, message_handlert &message_handler)
    : smt2_tokenizert(_in), log(message_handler)
  {
  }

  std::optional<irept> operator()();

protected:
  messaget log;
};

std::optional<irept> smt2irept::operator()()
{
  try
  {
    std::stack<irept> stack;

    while(true)
    {
      auto token = next_token();

      switch(token)
      {
      case END_OF_FILE:
        if(stack.empty())
          return {};
        else
          throw error("unexpected end of file");

      case STRING_LITERAL:
      case NUMERAL:
      case SYMBOL:
      {
        irept leaf{token.text};
        // A quoted symbol or a string literal can have the text of a numeral,
        // as |#x2a| and "42" do, without being one. Mark them, using the same
        // comments as smt2_parsert and the C front end.
        if(token.kind == STRING_LITERAL)
          leaf.set(ID_C_string_constant, true);
        else if(token.quoted_symbol)
          leaf.set(ID_C_quoted, true);
        if(stack.empty())
          return leaf; // all done!
        else
          stack.top().get_sub().push_back(std::move(leaf));
        break;
      }

      case OPEN: // '('
        // produce sub-irep
        stack.push(irept());
        break;

      case CLOSE: // ')'
        // done with sub-irep
        if(stack.empty())
          throw error("unexpected ')'");
        else
        {
          irept tmp = stack.top();
          stack.pop();

          if(stack.empty())
            return tmp; // all done!

          stack.top().get_sub().push_back(tmp);
          break;
        }

      case NONE:
      case KEYWORD:
        throw error("unexpected token");
      }
    }
  }
  catch(const smt2_errort &e)
  {
    log.error().source_location.set_line(e.get_line_no());
    log.error() << e.what() << messaget::eom;
    return {};
  }
}

std::optional<irept>
smt2irep(std::istream &in, message_handlert &message_handler)
{
  return smt2irept(in, message_handler)();
}
