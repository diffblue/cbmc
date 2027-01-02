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
#include "loop_sketch.h"

#include <algorithm>
#include <cctype>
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

static constexpr std::size_t sketch_digits = 16;
static const char hex_digits[] = "0123456789abcdef";

std::string real_loop_id(
  const irep_idt &function_id,
  std::size_t index,
  std::uint64_t sketch)
{
  std::string digits(sketch_digits, '0');
  for(std::size_t i = sketch_digits; i > 0; --i)
  {
    digits[i - 1] = hex_digits[sketch & 0xf];
    sketch >>= 4;
  }
  return real_loop_id(function_id, index) + "-" + digits;
}

std::optional<real_loop_idt>
parse_real_loop_id(const std::string &loop_nr_label)
{
  if(!has_prefix(loop_nr_label, real_loop_id_prefix))
    return {};

  const std::string rest =
    loop_nr_label.substr(std::strlen(real_loop_id_prefix));
  const std::size_t dash = rest.find('-');
  const auto index = string2optional_size_t(rest.substr(0, dash));
  if(!index.has_value())
    return {};
  if(dash == std::string::npos)
    return real_loop_idt{*index, {}};

  const std::string digits = rest.substr(dash + 1);
  if(
    digits.size() != sketch_digits ||
    !std::all_of(
      digits.begin(),
      digits.end(),
      [](unsigned char c) { return std::isxdigit(c) != 0; }))
  {
    return {};
  }
  return real_loop_idt{*index, string2optional<std::uint64_t>(digits, 16)};
}

// Thresholds of the similarity of sketches for resolve_real_loop_id. They
// were chosen by replaying the histories of two projects, and may need to be
// adjusted as more data becomes available.
/// A loop matches a sketch if its similarity is at least this value ...
static constexpr double sketch_match_threshold = 0.5;
/// ... and the similarity of every other loop is lower by at least this.
static constexpr double sketch_match_margin = 0.1;
/// Below this similarity a loop is considered changed.
static constexpr double sketch_unchanged_threshold = 0.8;

real_loop_resolutiont resolve_real_loop_id(
  const namespacet &ns,
  const irep_idt &function_id,
  const goto_programt &goto_program,
  const real_loop_idt &id)
{
  const auto loops = real_loops(ns, goto_program);
  std::optional<goto_programt::const_targett> by_index;
  if(id.index < loops.size())
    by_index = loops[id.index];

  if(!id.sketch.has_value())
    return {by_index, {}};

  auto current_id = [&](goto_programt::const_targett loop)
  {
    const std::size_t index = static_cast<std::size_t>(
      std::find(loops.begin(), loops.end(), loop) - loops.begin());
    return real_loop_id(
      function_id, index, loop_sketch(ns, goto_program, loop));
  };

  // the most similar and the second most similar loop
  std::optional<goto_programt::const_targett> best;
  double best_similarity = 0, second_similarity = 0;
  for(const auto &loop : loops)
  {
    const double similarity =
      loop_sketch_similarity(*id.sketch, loop_sketch(ns, goto_program, loop));
    if(!best.has_value() || similarity > best_similarity)
    {
      second_similarity = best_similarity;
      best = loop;
      best_similarity = similarity;
    }
    else if(similarity > second_similarity)
      second_similarity = similarity;
  }

  if(
    best.has_value() && best_similarity >= sketch_match_threshold &&
    best_similarity - second_similarity >= sketch_match_margin)
  {
    const bool changed = best_similarity < sketch_unchanged_threshold;
    if(best != by_index)
    {
      return {
        best,
        std::string{"the loop has "} +
          (changed ? "moved and changed" : "moved") +
          "; its current identifier is " + current_id(*best)};
    }
    if(changed)
    {
      return {
        best,
        "the loop has changed; its current identifier is " + current_id(*best)};
    }
    return {best, {}};
  }

  if(by_index.has_value())
  {
    return {
      by_index,
      "no loop clearly matches the sketch; using the loop with the same "
      "index, whose current identifier is " +
        current_id(*by_index)};
  }

  return {{}, {}};
}

/// \return The real-loop ID, including the sketch, of the loop closed by
///   \p backwards_goto, or an empty optional if it is a pseudo-loop
static std::optional<std::string> real_loop_id(
  const namespacet &ns,
  const irep_idt &function_id,
  const goto_programt &goto_program,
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
    function_id,
    static_cast<std::size_t>(it - loops.begin()),
    loop_sketch(ns, goto_program, *it));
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

          const auto real_id =
            real_loop_id(ns, function_id, goto_program, loops, instruction);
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
          const auto real_id =
            real_loop_id(ns, function_id, goto_program, loops, instruction);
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
      const auto real_id =
        real_loop_id(ns, function_id, goto_program, real, instruction);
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
