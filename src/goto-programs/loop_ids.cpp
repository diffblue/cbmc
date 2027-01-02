/*******************************************************************\

Module: Loop IDs

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// Loop IDs

#include "loop_ids.h"

#include <util/json_irep.h>
#include <util/namespace.h>
#include <util/prefix.h>
#include <util/simplify_expr.h>
#include <util/string2int.h>
#include <util/xml_irep.h>

#include "goto_model.h"

#include <algorithm>
#include <cstring>
#include <iostream>

bool is_pseudo_loop(
  const namespacet &ns,
  const goto_programt::instructiont &backwards_goto)
{
  PRECONDITION(backwards_goto.is_backwards_goto());
  return simplify_expr(backwards_goto.condition(), ns).is_false();
}

std::vector<goto_programt::const_targett>
real_loops(const namespacet &ns, const goto_programt &goto_program)
{
  std::vector<goto_programt::const_targett> result;
  for(auto it = goto_program.instructions.begin();
      it != goto_program.instructions.end();
      ++it)
  {
    if(it->is_backwards_goto() && !is_pseudo_loop(ns, *it))
      result.push_back(it);
  }
  return result;
}

std::string real_loop_id(const irep_idt &function_id, std::size_t index)
{
  return id2string(function_id) + "." + real_loop_id_prefix +
         std::to_string(index);
}

std::optional<std::size_t> real_loop_index(const std::string &loop_nr_label)
{
  if(!has_prefix(loop_nr_label, real_loop_id_prefix))
    return {};
  return string2optional_size_t(
    loop_nr_label.substr(std::strlen(real_loop_id_prefix)));
}

/// \return The real-loop ID of the loop closed by \p backwards_goto, or an
///   empty optional if it is a pseudo-loop
static std::optional<std::string> real_loop_id(
  const irep_idt &function_id,
  const std::vector<goto_programt::const_targett> &loops,
  const goto_programt::instructiont &backwards_goto)
{
  const auto it = std::find_if(
    loops.begin(),
    loops.end(),
    [&backwards_goto](goto_programt::const_targett loop)
    { return &*loop == &backwards_goto; });
  if(it == loops.end())
    return {};
  return real_loop_id(
    function_id, static_cast<std::size_t>(it - loops.begin()));
}

void show_loop_ids(
  ui_message_handlert::uit ui,
  const goto_modelt &goto_model)
{
  const namespacet ns{goto_model.symbol_table};
  show_loop_ids(ui, ns, goto_model.goto_functions);
}

void show_loop_ids(
  ui_message_handlert::uit ui,
  const namespacet &ns,
  const irep_idt &function_id,
  const goto_programt &goto_program)
{
  const auto loops = real_loops(ns, goto_program);

  switch(ui)
  {
    case ui_message_handlert::uit::PLAIN:
    {
      for(const auto &instruction : goto_program.instructions)
      {
        if(instruction.is_backwards_goto())
        {
          std::cout << "Loop "
                    << goto_programt::loop_id(function_id, instruction) << ":"
                    << "\n";

          std::cout << "  " << instruction.source_location() << "\n";

          const auto real_id = real_loop_id(function_id, loops, instruction);
          if(real_id.has_value())
            std::cout << "  real loop " << *real_id << "\n";
          else
            std::cout << "  pseudo-loop, never iterates\n";

          std::cout << "\n";
        }
      }
      break;
    }
    case ui_message_handlert::uit::XML_UI:
    {
      for(const auto &instruction : goto_program.instructions)
      {
        if(instruction.is_backwards_goto())
        {
          std::string id =
            id2string(goto_programt::loop_id(function_id, instruction));

          xmlt xml_loop("loop", {{"name", id}}, {});
          xml_loop.new_element("loop-id").data=id;
          const auto real_id = real_loop_id(function_id, loops, instruction);
          if(real_id.has_value())
            xml_loop.new_element("real-loop-id").data = *real_id;
          else
            xml_loop.new_element("pseudo-loop");
          xml_loop.new_element() = xml(instruction.source_location());
          std::cout << xml_loop << "\n";
        }
      }
      break;
    }
    case ui_message_handlert::uit::JSON_UI:
      UNREACHABLE; // use function below
  }
}

static void show_loop_ids_json(
  const namespacet &ns,
  const irep_idt &function_id,
  const goto_programt &goto_program,
  json_arrayt &loops)
{
  const auto real = real_loops(ns, goto_program);

  for(const auto &instruction : goto_program.instructions)
  {
    if(instruction.is_backwards_goto())
    {
      std::string id =
        id2string(goto_programt::loop_id(function_id, instruction));

      json_objectt loop(
        {{"name", json_stringt(id)},
         {"sourceLocation", json(instruction.source_location())}});
      const auto real_id = real_loop_id(function_id, real, instruction);
      if(real_id.has_value())
        loop["realLoopId"] = json_stringt(*real_id);
      else
        loop["pseudoLoop"] = jsont::json_boolean(true);
      loops.push_back(std::move(loop));
    }
  }
}

void show_loop_ids(
  ui_message_handlert::uit ui,
  const namespacet &ns,
  const goto_functionst &goto_functions)
{
  switch(ui)
  {
    case ui_message_handlert::uit::PLAIN:
    case ui_message_handlert::uit::XML_UI:
      for(const auto &f: goto_functions.function_map)
        show_loop_ids(ui, ns, f.first, f.second.body);
      break;

    case ui_message_handlert::uit::JSON_UI:
    {
      json_objectt json_result;
      json_arrayt &loops=json_result["loops"].make_array();

      for(const auto &f : goto_functions.function_map)
        show_loop_ids_json(ns, f.first, f.second.body, loops);

      std::cout << ",\n" << json_result;
      break;
    }
  }
}
