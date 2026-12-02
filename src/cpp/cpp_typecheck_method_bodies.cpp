#include <algorithm>
#include <functional>
#include <optional>
#include <set>
/*******************************************************************\

Module: C++ Language Type Checking

Author: Daniel Kroening, kroening@cs.cmu.edu

\*******************************************************************/

/// \file
/// C++ Language Type Checking

#ifdef DEBUG
#endif

#include <util/arith_tools.h>
#include <util/c_types.h>
#include <util/message.h>
#include <util/symbol_table_base.h>

#include "cpp_typecheck.h"

/// Per N5008 [temp.variadic]/16: the instantiation of a pack expansion whose
/// pack(s) expand to zero elements produces an empty list.  When a function
/// (or member function) template is instantiated with an empty type pack, a
/// pack expansion appearing as a template argument in the body -- e.g.
/// `Tr<U...>` for an empty `U` -- must collapse to `Tr<>`.  Otherwise the
/// argument keeps the (now unbound) pack reference, the surrounding `cpp_name`
/// fails to resolve, and the expression is silently left un-typechecked (so a
/// constexpr body folds to a wrong value).
///
/// This removes such zero-length pack-expansion *arguments* from every
/// template-argument list in \p body.  An argument is removed only when its
/// pack expansion is at its own level (it carries `ID_ellipsis`) and refers to
/// an empty pack; an argument that merely *contains* an empty pack nested
/// inside (e.g. `Outer<U...>`, whose ellipsis sits on the inner argument) is
/// kept and recursed into so the inner expansion is collapsed in place.
///
/// Empty packs are those recorded with size zero in the current
/// `template_map` (non-empty packs have already had their name substituted and
/// their `...` removed by the caller).
void cpp_typecheckt::remove_empty_pack_expansion_args(exprt &body)
{
  if(template_map.pack_size_map.empty())
    return;

  std::set<std::string> ep_names;
  for(const auto &ps : template_map.pack_size_map)
  {
    if(ps.second != 0)
      continue;
    const std::string f = id2string(ps.first);
    auto p = f.rfind("::");
    ep_names.insert(p != std::string::npos ? f.substr(p + 2) : f);
  }
  if(ep_names.empty())
    return;

  // Does \p n reference (anywhere) one of the empty packs?
  std::function<bool(const irept &)> refers_empty_pack =
    [&](const irept &n) -> bool
  {
    if(n.id() == ID_template_parameter_symbol_type)
    {
      const std::string f = id2string(n.get(ID_identifier));
      auto p = f.rfind("::");
      if(ep_names.count(p != std::string::npos ? f.substr(p + 2) : f))
        return true;
    }
    if(n.id() == ID_name && ep_names.count(id2string(n.get(ID_identifier))))
      return true;
    for(const auto &s : n.get_sub())
      if(refers_empty_pack(s))
        return true;
    for(const auto &ns : n.get_named_sub())
      if(refers_empty_pack(ns.second))
        return true;
    return false;
  };

  auto is_empty_pack_expansion = [&](const irept &a) -> bool
  {
    const bool is_expansion =
      a.get_bool(ID_ellipsis) || a.find(ID_type).get_bool(ID_ellipsis);
    return is_expansion && refers_empty_pack(a);
  };

  // [temp.variadic]/16 with [class.base.init]/1: a mem-initializer that is
  // itself a pack expansion over empty packs (`leaf<Ul, Tl>()...' with Ul,
  // Tl empty, libc++'s __tuple_impl) expands to no mem-initializer at all
  const auto is_empty_mem_initializer_expansion = [&](const irept &a) -> bool
  {
    return a.id() == ID_code && a.get(ID_statement) == ID_member_initializer &&
           a.get_bool(ID_ellipsis) && refers_empty_pack(a);
  };

  std::function<void(irept &)> strip = [&](irept &node)
  {
    if(node.id() == ID_template_args)
    {
      auto &args = node.add(ID_arguments).get_sub();
      args.erase(
        std::remove_if(args.begin(), args.end(), is_empty_pack_expansion),
        args.end());
    }
    // in the member-initializer list, or already moved into the
    // constructor's body block
    {
      auto &subs = node.get_sub();
      subs.erase(
        std::remove_if(
          subs.begin(), subs.end(), is_empty_mem_initializer_expansion),
        subs.end());
    }
    for(auto &s : node.get_sub())
      strip(s);
    for(auto &ns : node.get_named_sub())
      strip(ns.second);
  };
  strip(static_cast<irept &>(body));
}

/// \return whether the pack element \p type is cv-qualified (such as
///   const S), so that naming it by its class's tag would lose the qualifiers
static bool is_qualified_pack_element(const typet &type)
{
  return type.get_bool(ID_C_constant) || type.get_bool(ID_C_volatile);
}

/// \return the names of the template parameter packs and function parameter
///   packs that the lambda-expression \p lambda declares
///   (`[]<std::size_t... I>(auto... a)`: I and a)
static std::set<irep_idt> lambda_pack_names(const irept &lambda)
{
  std::set<irep_idt> names;
  for(const irep_idt &list : {ID_template_parameters, ID_parameters})
  {
    for(const auto &declaration : lambda.find(list).get_sub())
    {
      for(const auto &declarator : declaration.get_sub())
      {
        if(
          !declaration.get_bool(ID_ellipsis) &&
          !declarator.get_bool(ID_ellipsis) &&
          !declarator.find(ID_type).get_bool(ID_ellipsis))
        {
          continue;
        }
        for(const auto &component : declarator.find(ID_name).get_sub())
        {
          if(component.id() == ID_name)
            names.insert(component.get(ID_identifier));
        }
      }
    }
  }
  return names;
}

/// N5008 [expr.prim.fold]/1-3: reduce a fold expression over this member
/// function template's parameter pack.  The free-function-template body
/// expander in cpp_instantiate_template already handles folds; a MEMBER
/// function template body is prepared here instead, so without this the
/// fold's bare pack reference (e.g. `a` in `(a + ...)`) is left
/// unexpanded, fails to resolve, and the whole body is dropped ("no body
/// for callee").  A unary right fold `(pat op ...)` over an N-element pack
/// becomes the right-associated tree `pat0 op (pat1 op ... op patN-1)`; a
/// unary left fold `(... op pat)` the left-associated tree
/// `((pat0 op pat1) op ...) op patN-1`; a binary fold `(init op ... op pat)`
/// is a left fold seeded by `init` ([expr.prim.fold]/3).  An empty pack
/// yields the operator identity ([temp.variadic]/14: && -> true,
/// || -> false, comma -> void(), approximated as 0); a single element
/// yields the sole substituted pattern.  Runs for every arity (0, 1, N),
/// independent of the pack-count-driven expansion of
/// prepare_deferred_method_body; also run before the eager conversion of a
/// constexpr member function template instance.
/// \param method_symbol: the member function template instance whose
///   body (its value) is rewritten
void cpp_typecheckt::reduce_parameter_pack_folds(symbolt &method_symbol)
{
  exprt &body = method_symbol.value;
  // For an N>=2 pack, typecheck_compound_declarator replicated the pack
  // parameter into `base$0..base$N-1`; recover N per base from those
  // names.  (#expanded_param_packs records the same when present.)
  std::map<irep_idt, std::size_t> dollar_counts;
  const irept &eprec_f =
    method_symbol.type.find(irep_idt{"#expanded_param_packs"});
  if(eprec_f.is_not_nil() && !eprec_f.get_sub().empty())
  {
    for(const auto &e : eprec_f.get_sub())
      if(e.get_size_t(ID_size) >= 2)
        dollar_counts[e.id()] = e.get_size_t(ID_size);
    }
    if(method_symbol.type.id() == ID_code)
    {
      std::map<irep_idt, std::size_t> scan;
      for(const auto &p : to_code_type(method_symbol.type).parameters())
      {
        const std::string bn = id2string(p.get_base_name());
        const auto dollar = bn.rfind('$');
        if(dollar == std::string::npos || dollar + 1 >= bn.size())
          continue;
        if(bn.find_first_not_of("0123456789", dollar + 1) != std::string::npos)
          continue;
        ++scan[irep_idt{bn.substr(0, dollar)}];
      }
      for(const auto &c : scan)
        if(c.second >= 2)
          dollar_counts[c.first] = c.second;
    }

    // For an empty (0) or single-element (1) pack no `base$k` parameters are
    // produced (the sole element keeps the plain name `base`; an empty pack
    // leaves no parameter at all), so the element count is taken from the
    // instantiated pack size recorded in template_map.  When the member
    // template has exactly one parameter pack this is unambiguous.
    bool have_low_size = template_map.pack_size_map.size() == 1;
    std::size_t low_size =
      have_low_size ? template_map.pack_size_map.begin()->second : 0;
    // Several packs may be live (enclosing templates, library instances);
    // this method's own pack is the one keyed under its template's name.
    if(!have_low_size && !template_map.pack_size_map.empty())
    {
      // key shape: `<class>::template::<n>::<pack>'; the method's name is
      // `<class>::<method><args>' -- match on the class prefix
      std::string prefix =
        id2string(method_symbol.name)
          .substr(0, id2string(method_symbol.name).find('<'));
      const auto last_scope = prefix.rfind("::");
      prefix = last_scope == std::string::npos
                 ? std::string{}
                 : prefix.substr(0, last_scope + 2);
      std::size_t matches = 0, matched_size = 0;
      for(const auto &ps : template_map.pack_size_map)
      {
        const std::string key = id2string(ps.first);
        if(!prefix.empty() && key.compare(0, prefix.size(), prefix) == 0)
        {
          ++matches;
          matched_size = ps.second;
        }
      }
      if(matches == 1)
      {
        have_low_size = true;
        low_size = matched_size;
      }
    }
    if(have_low_size && low_size >= 2)
      have_low_size = false; // an N>=2 pack is handled via base$k above

    // The base name (renamed to base$k) that a fold pattern references, if
    // this member replicated an N>=2 pack.
    std::function<irep_idt(const irept &)> fold_ref_base =
      [&](const irept &n) -> irep_idt
    {
      if(n.id() == ID_name && dollar_counts.count(n.get(ID_identifier)))
        return n.get(ID_identifier);
      for(const auto &s : n.get_sub())
        if(irep_idt r = fold_ref_base(s); !r.empty())
          return r;
      for(const auto &ns : n.get_named_sub())
        if(irep_idt r = fold_ref_base(ns.second); !r.empty())
          return r;
      return irep_idt{};
    };
    std::function<void(irept &, const irep_idt &, const irep_idt &)>
      fold_rename = [&](irept &n, const irep_idt &base, const irep_idt &repl)
    {
      if(n.id() == ID_name && n.get(ID_identifier) == base)
        n.set(ID_identifier, repl);
      for(auto &s : n.get_sub())
        fold_rename(s, base, repl);
      for(auto &ns : n.get_named_sub())
        fold_rename(ns.second, base, repl);
    };

    auto identity_for = [](const irep_idt &fold_op) -> exprt
    {
      // [temp.variadic]/14: empty-pack unary fold values.  Only &&, ||, and
      // comma have a defined identity; comma yields void(), approximated
      // here (as in the free-function expander) by 0.
      if(fold_op == ID_and)
        return true_exprt{};
      if(fold_op == ID_or)
        return false_exprt{};
      return from_integer(0, signed_int_type());
    };

    // N5008 [temp.variadic]/9: the k-th element of the expansion
    // substitutes the k-th element of EVERY pack the pattern references.
    // Besides the function parameter pack (renamed to base$k), a deduced
    // template pack of the same length -- the `A' in `(f<A>(a), ...)' --
    // becomes its k-th element.  Left in place, its name resolved to the
    // pack's FIRST element in every instance of the pattern.
    auto substitute_template_pack_elements =
      [this](irept &pattern, std::size_t n, std::size_t k)
    {
      auto short_name = [](const irep_idt &id)
      {
        const std::string s = id2string(id);
        const auto p = s.rfind("::");
        return p != std::string::npos ? s.substr(p + 2) : s;
      };
      std::function<void(irept &)> substitute = [&](irept &t)
      {
        if(
          t.id() == ID_cpp_name && t.get_sub().size() == 1 &&
          t.get_sub().front().id() == ID_name)
        {
          const std::string name =
            short_name(t.get_sub().front().get(ID_identifier));
          for(const auto &pe : template_map.pack_args_map)
          {
            if(pe.second.size() == n && short_name(pe.first) == name)
            {
              t = pe.second[k];
              return;
            }
          }
          for(const auto &pe : template_map.pack_expr_map)
          {
            if(pe.second.size() == n && short_name(pe.first) == name)
            {
              t = pe.second[k];
              return;
            }
          }
        }
        for(auto &sub : t.get_sub())
          substitute(sub);
        for(auto &ns : t.get_named_sub())
          substitute(ns.second);
      };
      substitute(pattern);
    };

    // the packs of the lambda-expressions that enclose the node being
    // reduced
    std::vector<std::set<irep_idt>> lambda_packs;
    std::function<bool(const irept &)> mentions_lambda_pack =
      [&](const irept &n) -> bool
    {
      if(n.id() == ID_name)
      {
        for(const auto &packs : lambda_packs)
          if(packs.count(n.get(ID_identifier)) != 0)
            return true;
      }
      for(const auto &sub : n.get_sub())
        if(mentions_lambda_pack(sub))
          return true;
      for(const auto &ns : n.get_named_sub())
        if(mentions_lambda_pack(ns.second))
          return true;
      return false;
    };
    std::function<void(irept &)> reduce_folds = [&](irept &node)
    {
      // N5008 [expr.prim.lambda.closure]/4, [temp.variadic]/8: a fold in the
      // body of a lambda over a pack of the lambda itself (a generic
      // lambda's `auto... a', a template lambda's `std::size_t... I') is
      // expanded when the closure's call operator is instantiated; it is no
      // fold over this function's packs.  Reduced as a one-element fold
      // here because the pattern `f(a)' names a parameter f of this
      // function, it called f once, with every element of the pack.
      if(node.id() == "lambda")
      {
        lambda_packs.push_back(lambda_pack_names(node));
        for(auto &s : node.get_sub())
          reduce_folds(s);
        for(auto &ns : node.get_named_sub())
          reduce_folds(ns.second);
        lambda_packs.pop_back();
        return;
      }
      const bool is_right = node.id() == irep_idt("cpp_right_fold");
      const bool is_left = node.id() == irep_idt("cpp_left_fold");
      const bool is_binary = node.id() == irep_idt("cpp_binary_fold");
      const irept *pattern = nullptr;
      irept init_expr;
      // N5008 [expr.prim.fold]/3: `(init op ... op pack)' is a binary LEFT
      // fold, `(pack op ... op init)' a binary RIGHT fold -- the pack may be
      // on either side.
      bool binary_pack_left = false;
      // does this operand name a pack: a replicated `base$k' name (N>=2), a
      // pack recorded in the template map (0/1 elements), or one of this
      // method's own parameters (a single-element pack keeps its name)
      std::function<bool(const irept &)> mentions_pack =
        [&](const irept &n) -> bool
      {
        if(n.id() == ID_name)
        {
          const irep_idt &id = n.get(ID_identifier);
          if(dollar_counts.count(id))
            return true;
          for(const auto &ps : template_map.pack_size_map)
          {
            const std::string full = id2string(ps.first);
            const auto q = full.rfind("::");
            if(
              (q == std::string::npos ? full : full.substr(q + 2)) ==
              id2string(id))
              return true;
          }
          if(method_symbol.type.id() == ID_code)
            for(const auto &prm : to_code_type(method_symbol.type).parameters())
              if(prm.get_base_name() == id)
                return true;
          // an EMPTY function parameter pack leaves no parameter behind: a
          // name that nothing in scope binds is the pack
          if(cpp_scopes.current_scope()
               .lookup(id, cpp_scopet::RECURSIVE)
               .empty())
            return true;
        }
        for(const auto &sub : n.get_sub())
          if(mentions_pack(sub))
            return true;
        for(const auto &ns : n.get_named_sub())
          if(mentions_pack(ns.second))
            return true;
        return false;
      };
      if((is_right || is_left) && !node.get_sub().empty())
        pattern = &node.get_sub().front();
      else if(is_binary && node.get_sub().size() >= 2)
      {
        if(
          !mentions_pack(node.get_sub()[1]) && mentions_pack(node.get_sub()[0]))
        {
          binary_pack_left = true;
          init_expr = node.get_sub()[1];
          pattern = &node.get_sub()[0];
        }
        else
        {
          init_expr = node.get_sub()[0];
          pattern = &node.get_sub()[1];
        }
      }
      if(pattern != nullptr && mentions_lambda_pack(*pattern))
        pattern = nullptr;
      if(pattern != nullptr)
      {
        const irep_idt fold_op = node.get(irep_idt("fold_op"));
        const irept pat = *pattern;
        const irep_idt base = fold_ref_base(pat);
        if(!base.empty())
        {
          // N>=2: build the associated tree over base$0..base$N-1.
          const std::size_t n = dollar_counts[base];
          auto elem = [&](std::size_t k) -> irept
          {
            irept c = pat;
            fold_rename(c, base, id2string(base) + "$" + std::to_string(k));
            substitute_template_pack_elements(c, n, k);
            reduce_folds(c);
            return c;
          };
          if(is_binary && binary_pack_left)
          {
            reduce_folds(init_expr);
            irept result = init_expr; // e0 op (e1 op (... op init))
            for(int k = static_cast<int>(n) - 1; k >= 0; --k)
            {
              irept bin(fold_op);
              bin.get_sub().push_back(elem(static_cast<std::size_t>(k)));
              bin.get_sub().push_back(result);
              result = bin;
            }
            node = result;
          }
          else if(is_binary)
          {
            reduce_folds(init_expr);
            irept result = init_expr; // (((init op e0) op e1) op ...)
            for(std::size_t k = 0; k < n; ++k)
            {
              irept bin(fold_op);
              bin.get_sub().push_back(result);
              bin.get_sub().push_back(elem(k));
              result = bin;
            }
            node = result;
          }
          else if(is_left)
          {
            irept result = elem(0); // ((e0 op e1) op ...) op eN-1
            for(std::size_t k = 1; k < n; ++k)
            {
              irept bin(fold_op);
              bin.get_sub().push_back(result);
              bin.get_sub().push_back(elem(k));
              result = bin;
            }
            node = result;
          }
          else // right fold: e0 op (e1 op (... op eN-1))
          {
            irept result = elem(n - 1);
            for(int k = static_cast<int>(n) - 2; k >= 0; --k)
            {
              irept bin(fold_op);
              bin.get_sub().push_back(elem(static_cast<std::size_t>(k)));
              bin.get_sub().push_back(result);
              result = bin;
            }
            node = result;
          }
          return;
        }
        // N5008 [temp.variadic]/9.2: a SINGLE-element function parameter pack
        // keeps its plain parameter name (no `base$k` replication), so a
        // fold whose pattern references exactly one of this method's own
        // parameters is a one-element fold regardless of how many OTHER
        // packs (e.g. the enclosing class template's) are in the map --
        // the pack_size_map.size()==1 gate below is only needed for the
        // EMPTY pack, where no parameter is left to witness the fold's
        // pack.
        bool single_by_param = false;
        if(method_symbol.type.id() == ID_code)
        {
          std::function<irep_idt(const irept &)> any_name =
            [&](const irept &n) -> irep_idt
          {
            if(n.id() == ID_name && !n.get(ID_identifier).empty())
              return n.get(ID_identifier);
            for(const auto &sn : n.get_sub())
              if(irep_idt r = any_name(sn); !r.empty())
                return r;
            for(const auto &ns : n.get_named_sub())
              if(irep_idt r = any_name(ns.second); !r.empty())
                return r;
            return irep_idt{};
          };
          const irep_idt pattern_name = any_name(pat);
          if(!pattern_name.empty())
          {
            std::size_t matches = 0;
            for(const auto &p : to_code_type(method_symbol.type).parameters())
              if(p.get_base_name() == pattern_name)
                ++matches;
            single_by_param = matches == 1;
          }
        }
        // N5008 [temp.variadic]/8: the fold's pack is the one its PATTERN
        // names -- size it from that pack's own binding instead of
        // requiring a replicated function parameter or a unique
        // pack_size_map entry.  This covers a fold over the ENCLOSING
        // CLASS template's pack inside a member function template that has
        // its own pack (`(0 + ... + get<_Ip>(bound_))` in libc++'s
        // __bind_back_op / __perfect_forward shape): both packs are live,
        // so neither gate above fires and the fold was left unexpanded --
        // "unexpected expression: cpp_binary_fold", body dropped.
        bool by_named_pack = false;
        std::size_t named_pack_n = 0;
        std::vector<exprt> named_pack_vals;
        std::string named_pack_short;
        if(!single_by_param && !have_low_size)
        {
          const auto short_of = [](const irep_idt &id) -> std::string
          {
            const std::string s2 = id2string(id);
            const auto q = s2.rfind("::");
            return q != std::string::npos ? s2.substr(q + 2) : s2;
          };
          std::function<void(const irept &, std::set<std::string> &)> names =
            [&](const irept &n, std::set<std::string> &out)
          {
            if(n.id() == ID_name && !n.get(ID_identifier).empty())
              out.insert(id2string(n.get(ID_identifier)));
            for(const auto &sn : n.get_sub())
              names(sn, out);
            for(const auto &ns : n.get_named_sub())
              names(ns.second, out);
          };
          std::set<std::string> pat_names;
          names(pat, pat_names);
          for(const auto &ps : template_map.pack_size_map)
          {
            const std::string sh = short_of(ps.first);
            if(pat_names.count(sh) == 0)
              continue;
            by_named_pack = true;
            named_pack_n = ps.second;
            named_pack_short = sh;
            const auto pe = template_map.pack_expr_map.find(ps.first);
            if(pe != template_map.pack_expr_map.end())
              named_pack_vals = pe->second;
            break;
          }
        }
        if(by_named_pack && named_pack_n >= 1)
        {
          // Build the associated tree, substituting the k-th VALUE of the
          // named non-type pack into each pattern copy
          // ([temp.variadic]/9).
          auto elem = [&](std::size_t k) -> irept
          {
            // the pattern may be the pack's name itself, `(I - ...)', which
            // replace_value_pack_ref (substituting below the node it is
            // given) did not replace: every element was the first value
            irept holder;
            holder.get_sub().push_back(pat);
            if(k < named_pack_vals.size())
            {
              replace_value_pack_ref(
                holder, named_pack_short, named_pack_vals[k]);
            }
            irept c = holder.get_sub().front();
            reduce_folds(c);
            return c;
          };
          if(is_binary)
          {
            reduce_folds(init_expr);
            irept result = init_expr;
            if(binary_pack_left) // e0 op (e1 op (... op init))
            {
              for(int k = static_cast<int>(named_pack_n) - 1; k >= 0; --k)
              {
                irept bin(fold_op);
                bin.get_sub().push_back(elem(static_cast<std::size_t>(k)));
                bin.get_sub().push_back(result);
                result = bin;
              }
            }
            else
            {
              for(std::size_t k = 0; k < named_pack_n; ++k)
              {
                irept bin(fold_op);
                bin.get_sub().push_back(result);
                bin.get_sub().push_back(elem(k));
                result = bin;
              }
            }
            node = result;
            return;
          }
          if(is_left) // ((e0 op e1) op ...) op eN-1
          {
            irept result = elem(0);
            for(std::size_t k = 1; k < named_pack_n; ++k)
            {
              irept bin(fold_op);
              bin.get_sub().push_back(result);
              bin.get_sub().push_back(elem(k));
              result = bin;
            }
            node = result;
            return;
          }
          // e0 op (e1 op (... op eN-1)): the innermost operand is the LAST
          // element; starting from the first, `(g(I), ...)' over 0..3
          // called g with 0, 1, 2 and 0 again
          irept result = elem(named_pack_n - 1);
          for(std::size_t k = named_pack_n - 1; k-- > 0;)
          {
            irept bin(fold_op);
            bin.get_sub().push_back(elem(k));
            bin.get_sub().push_back(result);
            result = bin;
          }
          node = result;
          return;
        }
        if(by_named_pack && named_pack_n == 0)
        {
          if(is_binary)
          {
            reduce_folds(init_expr);
            node = init_expr;
          }
          else
            node = identity_for(fold_op);
          return;
        }
        if(single_by_param || have_low_size)
        {
          const std::size_t n_elems =
            single_by_param ? std::size_t{1} : low_size;
          // Empty (0) or single (1) element: the pattern already references
          // the pack element by its plain name (or none, for 0), so no
          // renaming is needed.
          irept single = pat;
          reduce_folds(single);
          if(is_binary)
          {
            reduce_folds(init_expr);
            if(n_elems == 0)
              node = init_expr; // (init op ...) with empty pack -> init
            else
            {
              irept bin(fold_op); // (init op e0), or (e0 op init)
              if(binary_pack_left)
              {
                bin.get_sub().push_back(single);
                bin.get_sub().push_back(init_expr);
              }
              else
              {
                bin.get_sub().push_back(init_expr);
                bin.get_sub().push_back(single);
              }
              node = bin;
            }
          }
          else if(n_elems == 0)
            node = identity_for(fold_op);
          else
            node = single; // single element -> the pattern itself
          return;
        }
      }
      for(auto &s : node.get_sub())
        reduce_folds(s);
      for(auto &ns : node.get_named_sub())
        reduce_folds(ns.second);
    };
    if(
      !dollar_counts.empty() || have_low_size ||
      (method_symbol.type.id() == ID_code &&
       !to_code_type(method_symbol.type).parameters().empty()))
    {
      reduce_folds(static_cast<irept &>(body));
    }

    // N5008 [expr.sizeof]/4: `sizeof...(xs)' over this method's FUNCTION
    // parameter pack.  The general handler looks the name up among template
    // parameters and pack-size keys, which name the TYPE pack
    // (`_lambda_tp_0'), not `xs'; an N>=2 pack is counted from its
    // replicated parameters, a 0/1 pack from the recorded size (an empty pack
    // leaves no parameter to resolve `xs' to: "symbol 'xs' is unknown").
    if(!dollar_counts.empty() || have_low_size)
    {
      std::function<void(irept &)> reduce_sizeof_packs = [&](irept &node)
      {
        if(node.get_bool("#sizeof_pack"))
        {
          const irept &ta = node.find(ID_type_arg);
          if(ta.id() == ID_cpp_name && !ta.get_sub().empty())
          {
            const irep_idt &nm = ta.get_sub().front().get(ID_identifier);
            const auto dc = dollar_counts.find(nm);
            if(dc != dollar_counts.end())
            {
              static_cast<exprt &>(node) =
                from_integer(dc->second, size_type());
              return;
            }
            if(have_low_size && !nm.empty())
            {
              bool is_param = false;
              if(method_symbol.type.id() == ID_code)
                for(const auto &prm :
                    to_code_type(method_symbol.type).parameters())
                  if(prm.get_base_name() == nm)
                    is_param = true;
              const bool unbound = cpp_scopes.current_scope()
                                     .lookup(nm, cpp_scopet::RECURSIVE)
                                     .empty();
              if(is_param || unbound)
              {
                static_cast<exprt &>(node) =
                  from_integer(low_size, size_type());
                return;
              }
            }
          }
        }
        for(auto &sub : node.get_sub())
          reduce_sizeof_packs(sub);
        for(auto &ns : node.get_named_sub())
          reduce_sizeof_packs(ns.second);
      };
      reduce_sizeof_packs(static_cast<irept &>(body));
    }
}

/// N5008 [temp.variadic]/9: expand the body / member-initializer uses of a
/// function parameter pack that typecheck_compound_declarator replicated
/// into N parameters `base$0..base$N-1`.  Each pack-expansion use `pat...`
/// (a list element carrying ID_ellipsis that mentions the pack `base`) is
/// replaced by N copies of `pat`, the k-th with `base` renamed to `base$k`
/// and the ellipsis removed.  This must run before the single-element
/// substitution below, which strips ID_ellipsis unconditionally.  Acts only
/// when a multi-element expansion was recorded, so single-element/empty
/// bodies are untouched.
/// \param method_symbol: the member function template instance whose
///   body (its value) is rewritten
void cpp_typecheckt::expand_replicated_parameter_pack_uses(
  symbolt &method_symbol)
{
  exprt &body = method_symbol.value;
  const irept &eprec =
    method_symbol.type.find(irep_idt{"#expanded_param_packs"});
  std::map<irep_idt, std::size_t> pack_counts;
  if(eprec.is_not_nil() && !eprec.get_sub().empty())
  {
    for(const auto &e : eprec.get_sub())
      pack_counts[e.id()] = e.get_size_t(ID_size);
  }
  else if(method_symbol.type.id() == ID_code)
  {
    // N5008 [temp.variadic]/9: when a member of a class template partial
    // specialization `C<R(A...)>` is instantiated, the member's parameter
    // pack `A... a` is expanded into distinct parameters `a$0..a$k` by
    // `template_mapt` during instantiation, which -- unlike the in-class
    // `compound_type` path -- does not leave an `#expanded_param_packs`
    // record.  Recover the per-pack counts from the already-expanded
    // parameter names so the body's pack-expansion uses (`a...`, e.g. the
    // libstdc++ `function<R(A...)>::operator()` body
    // `_M_invoker(_M_functor, std::forward<A>(__args)...)`) expand to the
    // full arity instead of collapsing to one argument.  A replicated
    // parameter is named `base$k`; group by base and count.
    std::map<irep_idt, std::size_t> counts;
    for(const auto &p : to_code_type(method_symbol.type).parameters())
    {
      const std::string bn = id2string(p.get_base_name());
      const auto dollar = bn.rfind('$');
      if(dollar == std::string::npos || dollar + 1 >= bn.size())
        continue;
      if(bn.find_first_not_of("0123456789", dollar + 1) != std::string::npos)
        continue;
      ++counts[irep_idt{bn.substr(0, dollar)}];
    }
    // Only treat as a pack expansion when more than one element was
    // produced; a single `base$0` is an ordinary case handled by the
    // single-element substitution below.
    for(const auto &c : counts)
      if(c.second >= 2)
        pack_counts[c.first] = c.second;
  }
  if(!pack_counts.empty())
  {
    // The recorded pack base (if any) that a pack-expansion pattern node
    // mentions.
    // [temp.variadic]/8: a pack name is expanded by the innermost pack
    // expansion that contains it -- a nested pattern with its own `...'
    // (the `ls...' in `one(seq<Js>{}, ls...)...') is not searched
    std::function<irep_idt(const irept &, bool)> ref_base_rec =
      [&](const irept &n, bool root) -> irep_idt
    {
      if(!root && n.get_bool(ID_ellipsis))
        return irep_idt{};
      if(n.id() == ID_name && pack_counts.count(n.get(ID_identifier)))
        return n.get(ID_identifier);
      for(const auto &s : n.get_sub())
        if(irep_idt r = ref_base_rec(s, false); !r.empty())
          return r;
      for(const auto &ns : n.get_named_sub())
        if(irep_idt r = ref_base_rec(ns.second, false); !r.empty())
          return r;
      return irep_idt{};
    };
    const auto ref_base = [&](const irept &n) { return ref_base_rec(n, true); };

    std::function<void(irept &, const irep_idt &, const irep_idt &)> rename =
      [&](irept &n, const irep_idt &base, const irep_idt &repl)
    {
      if(n.id() == ID_name && n.get(ID_identifier) == base)
        n.set(ID_identifier, repl);
      for(auto &s : n.get_sub())
        rename(s, base, repl);
      for(auto &ns : n.get_named_sub())
        rename(ns.second, base, repl);
    };

    std::function<void(irept &)> expand = [&](irept &node)
    {
      const bool is_arg_list = node.id() == ID_arguments;
      irept::subt &sub = node.get_sub();
      irept::subt newsub;
      for(auto &child : sub)
      {
        // A pack-expansion use is detected either by a preserved
        // ID_ellipsis marker on the pattern (brace-init / member-init
        // contexts) or, in a function-call argument list -- where the
        // parser may drop the `...` -- by a *bare* reference to the pack
        // base name (a parameter pack may only legally appear in a pack
        // expansion, so a bare use of the base name is one).  The
        // bare-cpp_name restriction is essential: an argument that merely
        // *contains* the pack nested inside a larger expression -- e.g.
        // `fsum(rest...)` as the initializer expression of a member
        // initializer `sum(fsum(rest...))` -- is a *single* argument whose
        // own pack expansion sits on the inner call's argument (and carries
        // its own ID_ellipsis); expanding the outer argument per element
        // here would wrongly turn `sum(fsum(rest...))` into
        // `sum(fsum(rest$0), fsum(rest$1))`.  Such nested expansions are
        // reached by the recursion below and expanded at their own level.
        // A type template argument `decltype(vs)...` (a `type' or
        // `ambiguous' node) carries the ellipsis of its pack expansion on
        // the argument's type, as typecheck_template_args expects
        // ([temp.variadic]/5: a template-argument-list may contain pack
        // expansions); its pattern is that type.
        const bool type_argument_expansion =
          (child.id() == ID_type || child.id() == ID_ambiguous) &&
          child.find(ID_type).get_bool(ID_ellipsis);
        irep_idt base;
        if(type_argument_expansion)
          base = ref_base(child.find(ID_type));
        else if(
          child.get_bool(ID_ellipsis) ||
          (is_arg_list && child.id() == ID_cpp_name))
          base = ref_base(child);
        if(!base.empty())
        {
          const std::size_t n = pack_counts[base];
          for(std::size_t k = 0; k < n; ++k)
          {
            irept copy = child;
            copy.remove(ID_ellipsis);
            if(type_argument_expansion)
              copy.add(ID_type).remove(ID_ellipsis);
            rename(copy, base, id2string(base) + "$" + std::to_string(k));
            // N5008 [temp.variadic]/9: the k-th element of the expansion
            // substitutes the k-th element of EVERY pack the pattern
            // references.  Besides the function-parameter pack renamed
            // above, a bare reference to a deduced TEMPLATE type pack --
            // e.g. the explicit argument in `forward<A>(a)...` -- must
            // become that pack's k-th deduced type; leaving the whole
            // pack name in place makes the per-element call unresolvable
            // (deduction fails for every `forward` overload and the
            // enclosing body is dropped, the _Rb_tree
            // _M_emplace_hint_unique shape).
            std::function<void(irept &)> subst_type_pack = [&](irept &t)
            {
              if(
                t.id() == ID_cpp_name && t.get_sub().size() == 1 &&
                t.get_sub().front().id() == ID_name)
              {
                const std::string nm =
                  id2string(t.get_sub().front().get(ID_identifier));
                const auto p = nm.rfind("::");
                const std::string suf =
                  p != std::string::npos ? nm.substr(p + 2) : nm;
                for(const auto &pe : template_map.pack_args_map)
                {
                  const std::string key = id2string(pe.first);
                  const auto q = key.rfind("::");
                  const std::string ksuf =
                    q != std::string::npos ? key.substr(q + 2) : key;
                  if(ksuf == suf && pe.second.size() == n && k < n)
                  {
                    t = pe.second[k];
                    return;
                  }
                }
              }
              for(auto &s : t.get_sub())
                subst_type_pack(s);
              for(auto &ns : t.get_named_sub())
                subst_type_pack(ns.second);
            };
            subst_type_pack(copy);
            // ... and a NON-type template pack of the same length, e.g.
            // the enclosing class template's `Is' in `get<Is>(vs)...'
            // (libc++'s __dispatcher<_Is...>::__dispatch): its k-th
            // value, not the scalar convenience binding (the first).  A
            // nested pattern with its own `...' expands its packs itself.
            for(const auto &pe : template_map.pack_expr_map)
            {
              if(pe.second.size() != n || n < 2)
                continue;
              const std::string key = id2string(pe.first);
              const auto q = key.rfind("::");
              const std::string short_name =
                q != std::string::npos ? key.substr(q + 2) : key;
              const auto is_ref = [&short_name](const irept &t)
              {
                if(
                  t.id() != ID_cpp_name || t.get_sub().size() != 1 ||
                  t.get_sub().front().id() != ID_name)
                {
                  return false;
                }
                const std::string nm =
                  id2string(t.get_sub().front().get(ID_identifier));
                const auto p = nm.rfind("::");
                return (p != std::string::npos ? nm.substr(p + 2) : nm) ==
                       short_name;
              };
              // replace_value_pack_ref's shapes: a bare name, or a
              // template argument the parser left `ambiguous'
              std::function<void(irept &)> subst_value_pack = [&](irept &t)
              {
                for(auto &c : t.get_sub())
                {
                  if(c.get_bool(ID_ellipsis))
                    continue;
                  if(
                    is_ref(c) ||
                    (c.id() == ID_ambiguous && is_ref(c.find(ID_type))))
                  {
                    c = pe.second[k];
                  }
                  else
                    subst_value_pack(c);
                }
                for(auto &ns : t.get_named_sub())
                {
                  if(is_ref(ns.second))
                    ns.second = pe.second[k];
                  else if(!ns.second.get_bool(ID_ellipsis))
                    subst_value_pack(ns.second);
                }
              };
              subst_value_pack(copy);
            }
            expand(copy);
            newsub.push_back(copy);
          }
        }
        else
        {
          expand(child);
          newsub.push_back(child);
        }
      }
      sub.swap(newsub);
      for(auto &ns : node.get_named_sub())
        expand(ns.second);
    };
    expand(static_cast<irept &>(body));
  }
}

/// Shared preprocessing for a deferred method body about to be converted:
/// restore an instantiated member function template's template map
/// ([temp.inst]/4, from `\#fn_template_type` / `\#fn_template_args`), expand
/// the
/// body's uses of replicated function parameter packs ([temp.variadic]/9)
/// and drop zero-length pack expansions ([temp.variadic]/16).  Used by BOTH
/// the main typecheck_method_bodies drain and the deferred-member fixpoint
/// drain; the latter previously skipped all of this, so a member function
/// template instance drained there (e.g. via the odr-use requeue) failed to
/// convert ("symbol '__args' is unknown") and was silently left bodyless.
void cpp_typecheckt::prepare_deferred_method_body(symbolt &method_symbol)
{
  exprt &body = method_symbol.value;

  // N5008 [temp.spec.partial.match]: for a member of a PARTIAL
  // specialization instance, the enclosing class's parameters were bound
  // by deduction against the argument pattern; replay the deduction-time
  // pack bindings persisted on the class symbol (#spec_template_packs),
  // non-overriding.  Without them a CLASS-level pack reference in the
  // body -- e.g. the `get<_Idx>()...` call-argument expansion in libc++
  // __perfect_forward's `operator()` -- has no binding at drain time,
  // and the fn-param-driven expansion below drops the argument as an
  // empty pack ([temp.variadic]/16 misapplied), silently truncating the
  // call.
  {
    const irep_idt &class_id = method_symbol.type.get(ID_C_member_name);
    const symbolt *class_sym =
      class_id.empty() ? nullptr : symbol_table.lookup(class_id);
    if(class_sym != nullptr)
    {
      const irept &bindings =
        class_sym->type.find(irep_idt{"#spec_template_packs"});
      for(const auto &entry : bindings.get_sub())
      {
        const irep_idt pid = entry.get(ID_identifier);
        if(pid.empty())
          continue;
        if(entry.id() == irep_idt{"pack_types"})
        {
          if(
            template_map.pack_size_map.find(pid) !=
            template_map.pack_size_map.end())
            continue;
          std::vector<typet> elems;
          for(const auto &t : entry.get_sub())
            elems.push_back(static_cast<const typet &>(t));
          template_map.set_pack_size(pid, elems.size());
          if(!elems.empty())
          {
            if(elems.size() == 1)
              template_map.type_map.emplace(pid, elems.front());
            template_map.pack_args_map[pid] = std::move(elems);
          }
        }
        else if(entry.id() == irep_idt{"pack_exprs"})
        {
          if(
            template_map.pack_size_map.find(pid) !=
            template_map.pack_size_map.end())
            continue;
          std::vector<exprt> vals;
          for(const auto &v : entry.get_sub())
            vals.push_back(static_cast<const exprt &>(v));
          template_map.set_pack_size(pid, vals.size());
          if(!vals.empty())
          {
            if(vals.size() == 1)
              template_map.expr_map.emplace(pid, vals.front());
            template_map.pack_expr_map[pid] = std::move(vals);
          }
        }
      }
    }
  }

  // Per [temp.inst]/4: restore function template map if this
  // is an instantiated member function template.
  if(method_symbol.type.find(irep_idt{"#fn_template_type"}).is_not_nil())
  {
    template_map.build(
      static_cast<const template_typet &>(
        method_symbol.type.find(irep_idt{"#fn_template_type"})),
      static_cast<const cpp_template_args_tct &>(
        method_symbol.type.find(irep_idt{"#fn_template_args"})));

    // N5008 [temp.variadic]/5,8: with MULTIPLE parameter packs the flat
    // #fn_template_args list cannot encode the split between the packs
    // (std::pair's piecewise delegation target, two type packs + two
    // non-type index packs).  Replay the deduction-time pack bindings
    // persisted by instantiate_template.
    const irept &packs =
      method_symbol.type.find(irep_idt{"#fn_template_packs"});
    for(const auto &entry : packs.get_sub())
    {
      const irep_idt pid = entry.get(ID_identifier);
      if(entry.id() == ID_expression)
      {
        std::vector<exprt> vals;
        for(const auto &v : entry.get_sub())
          vals.push_back(static_cast<const exprt &>(v));
        template_map.set_pack_size(pid, vals.size());
        if(!vals.empty())
        {
          template_map.pack_expr_map[pid] = vals;
          template_map.expr_map[pid] = vals.front();
        }
        continue;
      }
      std::vector<typet> elems;
      for(const auto &t : entry.get_sub())
        elems.push_back(static_cast<const typet &>(t));
      template_map.set_pack_size(pid, elems.size());
      template_map.pack_args_map[pid] = elems;
      if(!elems.empty())
        template_map.type_map[pid] = elems.front();
    }

    // N5008 [temp.variadic]/16: an expansion over an EMPTY pack produces an
    // empty list.  With the pack bindings replayed above, drop
    // member-initializer arguments that reference an empty pack outside
    // `sizeof...` (which is just 0, [temp.variadic]/10) -- e.g.
    // `second(std::forward<_Args2>(std::get<_Indexes2>(__tuple2))...)` in
    // std::pair's piecewise delegation target with _Args2/_Indexes2 empty
    // becomes `second()`.  Left in place, the unsubstitutable pack
    // reference fails the body's conversion and the member is dropped.
    if(!packs.get_sub().empty())
    {
      std::set<std::string> empty_pack_shorts;
      for(const auto &entry : packs.get_sub())
      {
        if(!entry.get_sub().empty())
          continue;
        const std::string f = id2string(entry.get(ID_identifier));
        auto p = f.rfind("::");
        empty_pack_shorts.insert(p != std::string::npos ? f.substr(p + 2) : f);
      }
      if(!empty_pack_shorts.empty())
      {
        // an argument that merely contains an expansion of the empty pack
        // nested in a template argument list or a call (`sizes(list<T1...>{},
        // list<T2...>{}, 0)', the MSVC STL pair's `index_sequence_for<
        // _Types2...>{}') is kept: the nested expansion is empty there
        const irept *current_arg = nullptr;
        std::function<bool(const irept &)> refs_ep = [&](const irept &n)
        {
          if(n.get_bool("#sizeof_pack"))
            return false;
          if(&n != current_arg && n.get_bool(ID_ellipsis))
            return false;
          if(
            n.id() == ID_name &&
            empty_pack_shorts.count(id2string(n.get(ID_identifier))))
            return true;
          for(const auto &sn : n.get_sub())
            if(refs_ep(sn))
              return true;
          for(const auto &ns : n.get_named_sub())
            if(refs_ep(ns.second))
              return true;
          return false;
        };
        std::function<void(irept &)> drop = [&](irept &n)
        {
          if(n.id() == ID_code && n.get(ID_statement) == ID_member_initializer)
          {
            irept::subt &args = n.get_sub();
            args.erase(
              std::remove_if(
                args.begin(),
                args.end(),
                [&](const irept &a)
                {
                  current_arg = &a;
                  return refs_ep(a);
                }),
              args.end());
            return;
          }
          for(auto &sn : n.get_sub())
            drop(sn);
          for(auto &ns : n.get_named_sub())
            drop(ns.second);
        };
        drop(static_cast<irept &>(body));
      }
    }

    // N5008 [temp.variadic]/9: expand the remaining (non-empty)
    // pack-expansion mem-initializer arguments with the replayed pack
    // bindings -- `first(std::forward<_Args1>(std::get<_Indexes1>(
    // __tuple1))...)` in std::pair's piecewise delegation target mixes
    // a reference-type pack with a non-type index pack, which the
    // scalar convenience entries alone cannot expand; the unexpanded
    // ellipsis failed the body's conversion and the member was
    // dropped (std::map's piecewise-constructed key was havocked).
    expand_member_initializer_packs_in_body(
      static_cast<irept &>(body),
      template_map.pack_args_map,
      template_map.pack_expr_map);
  }

  reduce_parameter_pack_folds(method_symbol);

  expand_replicated_parameter_pack_uses(method_symbol);

  // N5008 [temp.variadic]/9: expand a call-argument pack expansion in the
  // body (e.g. `add(I...)` over a non-type parameter pack) to one argument
  // per element, substituting the pack's element value.  The in-class /
  // decltype paths use expand_call_argument_packs already; a function
  // template body reaches here without it, so a non-type pack call-argument
  // expansion would otherwise be left unexpanded.  Gated on a NON-type pack
  // being present (pack_expr_map): a body with only type / function-parameter
  // packs is already handled by the expansion above, and re-running the
  // call-argument expander over it would double-expand a function parameter
  // pack.  A deduced TYPE pack of two or more elements is expanded here too
  // ([temp.variadic]/9: `g(sizeof(Ts)...)`, `{__is_same(T, Ts)...}`): the
  // pack's name otherwise resolves to its FIRST element only
  // (template_mapt::type_map keeps the pack resolvable as a single type),
  // silently collapsing the expansion to one copy.  In template-packs-only
  // mode, so that a function-parameter pack expansion `g(a...)` -- driven by
  // pack_size_map and expanded at instantiation -- is not expanded a second
  // time.
  // N5008 [temp.variadic]/16: the instantiation of a pack expansion over an
  // EMPTY pack produces an empty list -- `{_StrongOrd,
  // __type_to_enum<_Ts>()...}' with no `_Ts' is `{_StrongOrd}' (libc++'s
  // __get_comp_type for common_comparison_category_t<>).  An empty type
  // pack is recorded in pack_size_map only, and the pattern was otherwise
  // left in place, instantiated once with the empty pack's placeholder
  // type (`__type_to_enum<void>()'): an array of two elements instead of
  // one, and a constant evaluation that read the wrong element.
  bool has_empty_pack = false;
  for(const auto &ps : template_map.pack_size_map)
    if(ps.second == 0)
      has_empty_pack = true;
  if(!template_map.pack_expr_map.empty() || has_empty_pack)
    template_map.expand_call_argument_packs(static_cast<irept &>(body));
  else
  {
    bool has_multi_element_type_pack = false;
    for(const auto &pa : template_map.pack_args_map)
      if(pa.second.size() >= 2)
        has_multi_element_type_pack = true;
    if(has_multi_element_type_pack)
    {
      template_map.expand_call_argument_packs(
        static_cast<irept &>(body), /*only_nontype=*/true);
    }
  }

  // Per [temp.variadic]/9: substitute non-empty pack parameter
  // names in the body with their actual types.
  if(!template_map.pack_args_map.empty())
  {
    std::map<std::string, irep_idt> pack_subst;
    for(const auto &pa : template_map.pack_args_map)
    {
      // N5008 [temp.variadic]/9: single-element packs only -- a
      // >=2-element pack whose name still appears here is a pattern the
      // per-element expander above substitutes in lockstep; stamping the
      // front element would concretize every expansion copy to element 0
      // (the _Hashtable _Scoped_node mem-init shape).
      if(pa.second.size() != 1)
        continue;
      const std::string full = id2string(pa.first);
      auto p = full.rfind("::");
      const std::string sn = p != std::string::npos ? full.substr(p + 2) : full;
      const typet &t = pa.second.front();
      if(t.id() == ID_struct_tag && !is_qualified_pack_element(t))
      {
        // Use the full struct_tag identifier; resolve_scope can find
        // it directly via id_map / symbol_table.  Naive string-based
        // stripping breaks for nested template types.
        pack_subst[sn] = to_struct_tag_type(t).get_identifier();
      }
    }
    if(!pack_subst.empty())
    {
      // Returns whether `node` names one of the substituted packs.
      std::function<bool(irept &)> subst = [&](irept &node) -> bool
      {
        // N5008 [expr.sizeof]/4 + [temp.variadic]/10: `sizeof...(P)` is
        // a pack-size QUERY; stamping the single element's tag rewrote
        // it into the element type's BYTE size (the tuple
        // converting-element silent constructor drop).
        if(node.get_bool("#sizeof_pack"))
          return false;
        bool names_pack = false;
        if(
          node.id() == ID_name &&
          pack_subst.count(id2string(node.get(ID_identifier))))
        {
          node.set(
            ID_identifier, pack_subst.at(id2string(node.get(ID_identifier))));
          names_pack = true;
        }
        for(auto &s : node.get_sub())
          names_pack |= subst(s);
        for(auto &ns : node.get_named_sub())
          names_pack |= subst(ns.second);
        // N5008 [temp.variadic]/8-9: a pack expansion is expanded by the
        // packs its pattern names, so only a pattern naming a substituted
        // single-element pack becomes its one element.  Dropping every
        // ellipsis of the body also collapsed expansions of OTHER packs:
        // a one-element pack of the calling instantiation (`X` of
        // `call(X... x)` calling `inv(F(), x..., 0)`) is still in the
        // template map, and `cnt<C, Args...>` with two-element `Args`
        // got one template argument.
        if(names_pack)
          node.remove(ID_ellipsis);
        return names_pack;
      };
      subst(static_cast<irept &>(body));
    }
  }

  // Per [temp.variadic]/9: substitute non-empty pack parameter
  // names in the body with their actual types.
  if(!template_map.pack_args_map.empty())
  {
    std::map<std::string, irep_idt> pack_subst;
    for(const auto &pa : template_map.pack_args_map)
    {
      // N5008 [temp.variadic]/9: single-element packs only -- a
      // >=2-element pack whose name still appears here is a pattern the
      // per-element expander above substitutes in lockstep; stamping the
      // front element would concretize every expansion copy to element 0
      // (the _Hashtable _Scoped_node mem-init shape).
      if(pa.second.size() != 1)
        continue;
      const std::string full = id2string(pa.first);
      auto p = full.rfind("::");
      const std::string sn = p != std::string::npos ? full.substr(p + 2) : full;
      const typet &t = pa.second.front();
      if(t.id() == ID_struct_tag && !is_qualified_pack_element(t))
      {
        std::string tag = id2string(to_struct_tag_type(t).get_identifier());
        if(tag.substr(0, 4) == "tag-")
          tag = tag.substr(4);
        pack_subst[sn] = tag;
      }
    }
    if(!pack_subst.empty())
    {
      std::function<void(irept &)> subst = [&](irept &node)
      {
        // see above: keep `sizeof...(P)` operands intact
        // ([expr.sizeof]/4)
        if(node.get_bool("#sizeof_pack"))
          return;
        if(
          node.id() == ID_name &&
          pack_subst.count(id2string(node.get(ID_identifier))))
          node.set(
            ID_identifier, pack_subst.at(id2string(node.get(ID_identifier))));
        for(auto &s : node.get_sub())
          subst(s);
        for(auto &ns : node.get_named_sub())
          subst(ns.second);
      };
      subst(static_cast<irept &>(body));
    }
  }

  // Per [temp.variadic]/16: remove empty pack expansion
  // expressions from member initializers in the body.
  if(!template_map.pack_size_map.empty())
  {
    std::set<std::string> ep_names;
    for(const auto &ps : template_map.pack_size_map)
      if(ps.second == 0)
      {
        const std::string f = id2string(ps.first);
        auto p = f.rfind("::");
        ep_names.insert(p != std::string::npos ? f.substr(p + 2) : f);
      }
    if(!ep_names.empty())
    {
      std::function<bool(const irept &)> has_ep = [&](const irept &n) -> bool
      {
        if(n.id() == ID_template_parameter_symbol_type)
        {
          const std::string f = id2string(n.get(ID_identifier));
          auto p = f.rfind("::");
          if(ep_names.count(p != std::string::npos ? f.substr(p + 2) : f))
            return true;
        }
        if(n.id() == ID_name && ep_names.count(id2string(n.get(ID_identifier))))
          return true;
        for(const auto &s : n.get_sub())
          if(has_ep(s))
            return true;
        for(const auto &ns : n.get_named_sub())
          if(has_ep(ns.second))
            return true;
        return false;
      };
      // Check member_initializers in the declarator (if present)
      irept &mi = method_symbol.value.add(ID_member_initializers);
      if(mi.is_not_nil())
      {
        for(auto &init : mi.get_sub())
        {
          auto &subs = init.get_sub();
          subs.erase(
            std::remove_if(
              subs.begin(),
              subs.end(),
              [&](const irept &s) { return has_ep(s); }),
            subs.end());
        }
      }
    }
  }

  // N5008 [temp.variadic]/5,9: expand the body uses of a *function
  // template's own* value parameter pack (e.g. the `ts` in
  // `template<class T, class... Ts> R f(T t, Ts... ts) { g(ts...); }`).
  // Unlike a class parameter pack -- whose body uses are expanded by the
  // `#expanded_param_packs` block above using the names that
  // typecheck_compound_declarator replicated -- a function template's own
  // pack is deduced per call and its body is drained here; for a member
  // function template that body is *not* otherwise expanded (a free function
  // template's body is expanded in instantiate_template / by the call
  // resolver), so a pack-expansion call argument such as `g(ts...)` keeps
  // its `...` and fails to resolve ("symbol 'ts' is unknown").
  //
  // Drive the expansion from the *instantiated function's actual
  // parameters*, which are authoritative:
  //   * a call argument carrying ID_ellipsis whose referenced name `S`
  //     matches a single parameter `S` is a single-element pack -> strip the
  //     ellipsis (`g(ts...)` -> `g(ts)`);
  //   * one whose referenced name matches replicated parameters `S$0..S$k`
  //     (N >= 2) expands to one argument per parameter, `S` renamed to `S$i`;
  //   * one whose referenced name matches *no* parameter is a pack that was
  //     deduced empty (N == 0) -> drop the argument ([temp.variadic]/16).
  // Acts only on function-template instances (a `#fn_template_type` whose
  // trailing template parameter is a pack), and only on arguments that still
  // carry `...` (class-pack and struct_tag uses had theirs removed above),
  // so other contexts are unaffected.
  {
    const irept &fnt = method_symbol.type.find(irep_idt{"#fn_template_type"});
    bool own_pack = false;
    if(fnt.is_not_nil())
    {
      const auto &tps =
        static_cast<const template_typet &>(fnt).template_parameters();
      if(!tps.empty() && tps.back().get_bool(ID_ellipsis))
        own_pack = true;
    }
    if(own_pack && method_symbol.type.id() == ID_code)
    {
      // Group the current parameters by short name: an exact name maps to
      // itself; a replicated `stem$idx` name is collected under `stem`.
      const auto short_name = [](const irep_idt &id) -> std::string
      {
        const std::string s = id2string(id);
        const auto p = s.rfind("::");
        return p != std::string::npos ? s.substr(p + 2) : s;
      };
      std::set<std::string> exact_params;
      std::map<std::string, std::map<std::size_t, std::string>> indexed;
      for(const auto &prm : to_code_type(method_symbol.type).parameters())
      {
        const std::string pn = short_name(prm.get_identifier());
        const auto dollar = pn.rfind('$');
        if(
          dollar != std::string::npos && dollar + 1 < pn.size() &&
          pn.find_first_not_of("0123456789", dollar + 1) == std::string::npos)
          indexed[pn.substr(0, dollar)][std::stoul(pn.substr(dollar + 1))] = pn;
        else
          exact_params.insert(pn);
      }

      // Rename every short name `from` to `to` within a node.
      std::function<void(irept &, const std::string &, const irep_idt &)>
        rename = [&](irept &n, const std::string &from, const irep_idt &to)
      {
        if(n.id() == ID_name && short_name(n.get(ID_identifier)) == from)
          n.set(ID_identifier, to);
        for(auto &s : n.get_sub())
          rename(s, from, to);
        for(auto &ns : n.get_named_sub())
          rename(ns.second, from, to);
      };

      // The pack stem a pattern references: the first short name (matching
      // an exact or replicated parameter) found anywhere in the argument.
      // [temp.variadic]/8: a pack is expanded by the innermost expansion
      // that contains it; a nested pattern with its own `...' is skipped
      std::function<std::string(const irept &, bool)> referenced_stem_rec =
        [&](const irept &n, bool root) -> std::string
      {
        if(!root && n.get_bool(ID_ellipsis))
          return std::string{};
        if(n.id() == ID_name)
        {
          const std::string s = short_name(n.get(ID_identifier));
          if(exact_params.count(s) || indexed.count(s))
            return s;
        }
        for(const auto &s : n.get_sub())
          if(std::string r = referenced_stem_rec(s, false); !r.empty())
            return r;
        for(const auto &ns : n.get_named_sub())
          if(std::string r = referenced_stem_rec(ns.second, false); !r.empty())
            return r;
        return std::string{};
      };
      const auto referenced_stem = [&](const irept &n)
      { return referenced_stem_rec(n, true); };

      std::function<void(irept &)> expand_own = [&](irept &node)
      {
        // A mem-initializer stores its arguments as positional subs of the
        // member_initializer code node (no ID_arguments child): the same
        // [temp.variadic]/9 expansion applies -- the function parameter
        // pack in `__bound_args_(__bound_args...)` (libc++
        // __perfect_forward's constructor) must replicate to
        // `__bound_args$0..$k`.  Only ellipsis-carrying arguments are
        // touched, so the member-name sub is unaffected.
        if(
          node.id() == ID_arguments ||
          (node.id() == ID_code &&
           node.get(ID_statement) == ID_member_initializer))
        {
          irept::subt &args = node.get_sub();
          irept::subt out;
          for(auto &arg : args)
          {
            if(!arg.get_bool(ID_ellipsis))
            {
              expand_own(arg);
              out.push_back(arg);
              continue;
            }
            const std::string stem = referenced_stem(arg);
            // [temp.variadic]/8: an expansion whose pattern names no
            // parameter outside its nested expansions (`one(seq<Js>{},
            // ls...)...', over the template pack Js) is left to the
            // template-pack expansion; only its nested expansions are this
            // pass's business
            std::function<bool(const irept &)> has_nested_expansion =
              [&](const irept &n)
            {
              for(const auto &sn : n.get_sub())
                if(sn.get_bool(ID_ellipsis) || has_nested_expansion(sn))
                  return true;
              for(const auto &ns : n.get_named_sub())
              {
                if(
                  ns.second.get_bool(ID_ellipsis) ||
                  has_nested_expansion(ns.second))
                {
                  return true;
                }
              }
              return false;
            };
            if(stem.empty() && has_nested_expansion(arg))
            {
              expand_own(arg);
              out.push_back(arg);
              continue;
            }
            if(stem.empty())
            {
              // No stem matches this instance's parameters.  Drop the
              // expansion ONLY when a known-EMPTY pack governs it
              // ([temp.variadic]/16); an expansion whose pack is not
              // deducible from the parameter list HERE (e.g. `__u...` in
              // a delegating mem-initializer processed before the pack
              // parameters are replicated) must be left for the later
              // instantiation-time expansion -- dropping it truncated
              // the __tuple_impl delegation's argument list and the
              // constructor stopped resolving ([temp.variadic]/8:
              // lengths come from the packs expanded in the pattern).
              bool governed_by_empty = false;
              for(const auto &ps : template_map.pack_size_map)
              {
                if(ps.second != 0)
                  continue;
                const std::string key = id2string(ps.first);
                const auto q = key.rfind("::");
                const std::string suf =
                  q != std::string::npos ? key.substr(q + 2) : key;
                std::function<bool(const irept &)> names = [&](const irept &n)
                {
                  if(
                    n.id() == ID_name && id2string(n.get(ID_identifier)) == suf)
                    return true;
                  for(const auto &sn : n.get_sub())
                    if(names(sn))
                      return true;
                  for(const auto &ns : n.get_named_sub())
                    if(names(ns.second))
                      return true;
                  return false;
                };
                if(names(arg))
                {
                  governed_by_empty = true;
                  break;
                }
              }
              if(governed_by_empty)
                continue; // zero-length expansion: drop
              // The pack parameter may not be REPLICATED yet in this
              // instance's parameter list (path-dependent ordering
              // between parameter replication and mem-init expansion).
              // If the fn template's own trailing pack has a recorded
              // size k >= 1, replicate the argument by pack size,
              // renaming the value reference `name` -> `name$i`
              // ([temp.variadic]/9: one element per pack element; the
              // replicated parameter naming matches
              // expand_parameter_packs' `base$k` convention).
              {
                const irept &fnt2 =
                  method_symbol.type.find(irep_idt{"#fn_template_type"});
                std::size_t pack_sz = 0;
                bool have_sz = false;
                if(fnt2.is_not_nil())
                {
                  const auto &tps2 = static_cast<const template_typet &>(fnt2)
                                       .template_parameters();
                  if(!tps2.empty() && tps2.back().get_bool(ID_ellipsis))
                  {
                    const irep_idt pid2 =
                      tps2.back().id() == ID_type
                        ? tps2.back().type().get(ID_identifier)
                        : tps2.back().get(ID_identifier);
                    const auto it2 = template_map.pack_size_map.find(pid2);
                    if(it2 != template_map.pack_size_map.end())
                    {
                      pack_sz = it2->second;
                      have_sz = true;
                    }
                  }
                }
                // the VALUE name referenced by the pattern
                std::function<std::string(const irept &)> first_name =
                  [&](const irept &n) -> std::string
                {
                  if(n.id() == ID_name)
                    return id2string(n.get(ID_identifier));
                  for(const auto &sn : n.get_sub())
                  {
                    const std::string r = first_name(sn);
                    if(!r.empty())
                      return r;
                  }
                  for(const auto &ns : n.get_named_sub())
                  {
                    const std::string r = first_name(ns.second);
                    if(!r.empty())
                      return r;
                  }
                  return std::string{};
                };
                const std::string vname = first_name(arg);
                if(have_sz && !vname.empty())
                {
                  for(std::size_t k = 0; k < pack_sz; ++k)
                  {
                    irept copy = arg;
                    copy.remove(ID_ellipsis);
                    rename(copy, vname, vname + "$" + std::to_string(k));
                    out.push_back(copy);
                  }
                  continue;
                }
              }
              out.push_back(arg);
              continue; // keep for the later expansion pass
            }
            if(indexed.count(stem))
            {
              for(const auto &kv : indexed.at(stem))
              {
                irept copy = arg;
                copy.remove(ID_ellipsis);
                rename(copy, stem, kv.second);
                expand_own(copy);
                out.push_back(copy);
              }
            }
            else
            {
              // single-element pack: strip the ellipsis, keep the name
              arg.remove(ID_ellipsis);
              expand_own(arg);
              out.push_back(arg);
            }
          }
          args.swap(out);
        }
        else
          for(auto &s : node.get_sub())
            expand_own(s);
        for(auto &ns : node.get_named_sub())
          expand_own(ns.second);
      };
      expand_own(static_cast<irept &>(body));
    }
  }

  // Per [temp.variadic]/16: drop zero-length pack expansions from the
  // template-argument lists in the body (e.g. `Tr<U...>` -> `Tr<>` for an
  // empty `U`).
  remove_empty_pack_expansion_args(body);

  complete_constructor_template_initializers(method_symbol);
} // NOLINT(readability/fn_size)

/// N5008 [class.base.init]/9, /13, [class.default.ctor]: a constructor
/// initializes, in order, the virtual bases (in the most derived class),
/// the direct bases and the non-static data members its
/// mem-initializer-list does not name -- by default-initialization or from
/// their default member initializers -- and installs the virtual pointers
/// (Itanium C++ ABI 2.6).  typecheck_compound_body completes the list of
/// each non-template constructor (full_member_initialization) before
/// typecheck_member_function moves it into the body.  A constructor
/// TEMPLATE's specialization was never completed: its bases' default
/// constructors, the members' default member initializers and the vtable
/// pointer were missing.  Its mem-initializers are complete only after the
/// pack expansions of prepare_deferred_method_body (`leaf<I, T>(u)...`),
/// so complete the list here, from the leading member-initializer
/// statements of the body, once.
void cpp_typecheckt::complete_constructor_template_initializers(
  symbolt &method_symbol)
{
  if(
    method_symbol.type.id() != ID_code ||
    to_code_type(method_symbol.type).return_type().id() != ID_constructor ||
    method_symbol.type.find(irep_idt{"#fn_template_type"}).is_nil() ||
    method_symbol.value.get_bool("#member_initialization_complete"))
  {
    return;
  }
  exprt &value = method_symbol.value.id() == ID_cpp_not_typechecked &&
                     method_symbol.value.has_operands()
                   ? to_multi_ary_expr(method_symbol.value).op0()
                   : method_symbol.value;
  if(value.id() != ID_code || to_code(value).get_statement() != ID_block)
    return;
  const auto &parameters = to_code_type(method_symbol.type).parameters();
  if(
    parameters.empty() || parameters.front().type().id() != ID_pointer ||
    to_pointer_type(parameters.front().type()).base_type().id() !=
      ID_struct_tag)
  {
    return;
  }
  const struct_tag_typet &class_tag =
    to_struct_tag_type(to_pointer_type(parameters.front().type()).base_type());
  const symbolt *class_symbol = symbol_table.lookup(class_tag.get_identifier());
  if(class_symbol == nullptr || class_symbol->type.id() != ID_struct)
    return;
  const struct_typet &class_type = to_struct_type(class_symbol->type);

  // the leading statements are the mem-initializers (move_member_initializers)
  auto &statements = to_code_block(to_code(value)).statements();
  irept initializers(ID_member_initializers);
  std::size_t count = 0;
  while(count < statements.size() &&
        statements[count].get_statement() == ID_member_initializer)
  {
    initializers.get_sub().push_back(statements[count]);
    ++count;
  }

  cpp_save_scopet save_scope(cpp_scopes);
  cpp_scopes.set_scope(class_symbol->name);
  const std::size_t errors_before =
    get_message_handler().get_message_count(messaget::M_ERROR);
  try
  {
    check_member_initializers(
      class_type.bases(),
      class_type.components(),
      initializers,
      class_type.get(ID_name),
      class_type.get_bool(ID_template_class_instance));
    full_member_initialization(class_type, initializers);
  }
  catch(...)
  {
    // Without the completed list the constructor would not initialize the
    // bases and members its mem-initializer-list does not name, and the
    // body was left like that silently.  A SFINAE context (an eager
    // conversion of the constructor during a substitution) rolls the error
    // back; the constructor is then completed when it is converted again.
    if(
      get_message_handler().get_message_count(messaget::M_ERROR) ==
      errors_before)
    {
      error().source_location = method_symbol.location;
      error() << "C++ front-end could not complete the initialization of the "
              << "bases and members by constructor '" << method_symbol.base_name
              << "'" << eom;
    }
    throw;
  }

  code_blockt::operandst completed;
  for(const auto &initializer : initializers.get_sub())
    completed.push_back(static_cast<const exprt &>(initializer));
  for(std::size_t i = count; i < statements.size(); ++i)
    completed.push_back(statements[i]);
  value.operands().swap(completed);
  method_symbol.value.set("#member_initialization_complete", true);
}

cpp_typecheckt::body_lookup_limitst::body_lookup_limitst(
  cpp_typecheckt &_typecheck,
  const method_bodyt &method_body)
  : typecheck(_typecheck),
    saved_limit(_typecheck.lookup_source_limit),
    saved_ordinary_limit(_typecheck.ordinary_lookup_source_limit),
    saved_function(_typecheck.lookup_limits_function)
{
  typecheck.lookup_limits_function = method_body.method_symbol->name;
  typecheck.lookup_source_limit = std::numeric_limits<std::size_t>::max();
  typecheck.ordinary_lookup_source_limit =
    std::numeric_limits<std::size_t>::max();
  if(
    !method_body.limit_lookup_to_source_order &&
    !method_body.limit_ordinary_lookup_to_definition)
  {
    return;
  }
  const auto order =
    typecheck.definition_source_order.find(method_body.method_symbol->name);
  if(order == typecheck.definition_source_order.end())
    return;
  if(method_body.limit_lookup_to_source_order)
    typecheck.lookup_source_limit = order->second;
  else
    typecheck.ordinary_lookup_source_limit = order->second;
}

cpp_typecheckt::body_lookup_limitst::~body_lookup_limitst()
{
  typecheck.lookup_source_limit = saved_limit;
  typecheck.ordinary_lookup_source_limit = saved_ordinary_limit;
  typecheck.lookup_limits_function = saved_function;
}

/// Drain the deferred method-body queue.
///
/// Standard mapping (N5008 [temp.point]/1, [temp.point]/7, [temp.inst]/5):
/// this is CBMC's approximation of the *point of instantiation* model.  A
/// referenced function-template specialization needs only its *declaration*
/// instantiated at the reference ([temp.inst]/10); its *definition* is
/// instantiated at the POI that "immediately follows the namespace scope
/// declaration or definition that refers to the specialization".  Running this
/// drain *after* the namespace-scope `convert` loop (see
/// `cpp_typecheckt::typecheck`), with `while(!method_bodies.empty())` so that
/// bodies queued while converting another body are processed in a later
/// iteration, gives those definitions a clean, top-level context -- effectively
/// a "POI at end of translation unit".  Both member-function-template *and*
/// free-function-template specializations reach this queue (the latter via
/// `convert_non_template_declaration` -> `cpp_declarator_convertert` ->
/// `add_method_body` for non-`auto` bodies); the only definitions converted
/// inline are `auto`-return and `constexpr` ones that must fold/deduce
/// eagerly.
void cpp_typecheckt::typecheck_method_bodies()
{
  instantiation_stackt old_instantiation_stack;
  old_instantiation_stack.swap(instantiation_stack);

  // The bodies drained here are converted outside any constant-evaluation
  // context (see instantiating_deferred_body): a function-template call
  // resolved while converting one of them materialises a real instance, so a
  // directly-deduced type-internal parameter pack must be expanded to its
  // deduced arity ([temp.variadic]) rather than left for constant folding.
  const bool saved_deferred = instantiating_deferred_body;
  instantiating_deferred_body = true;
  struct restore_deferredt
  {
    cpp_typecheckt &ct;
    bool saved;
    ~restore_deferredt()
    {
      ct.instantiating_deferred_body = saved;
    }
  } restore_deferred{*this, saved_deferred};

  while(!method_bodies.empty() || release_referenced_held_back_bodies())
  {
    // Dangerous not to take a copy here. We'll have to make sure that
    // convert is never called with the same symbol twice.
    method_bodyt &method_body = *method_bodies.begin();
    symbolt &method_symbol = *method_body.method_symbol;

    // a speculatively instantiated candidate: convert the body only once
    // something converted refers to it (release_referenced_held_back_bodies)
    if(speculative_instances.count(method_symbol.name) != 0)
    {
      held_back_bodies.push_back(method_body);
      method_bodies.erase(method_bodies.begin());
      continue;
    }

    template_map.swap(method_body.template_map);
    instantiation_stack.swap(method_body.instantiation_stack);
    // restored at the end of this iteration (any exit)
    const body_lookup_limitst lookup_limits{*this, method_body};

    method_bodies.erase(method_bodies.begin());

    // Per [temp.variadic]/5: set pack_size_map for empty
    // variadic function template parameters.
    {
      const irept &c_tmpl = method_symbol.type.find(ID_C_template);
      if(c_tmpl.is_not_nil())
      {
        for(const auto &p :
            static_cast<const template_typet &>(c_tmpl).template_parameters())
        {
          if(p.get_bool(ID_ellipsis))
          {
            irep_idt pid = p.type().get(ID_identifier);
            if(
              !pid.empty() &&
              template_map.type_map.find(pid) == template_map.type_map.end())
              template_map.set_pack_size(pid, 0);
          }
        }
      }
    }

    exprt &body=method_symbol.value;
    if(body.id() == ID_cpp_not_typechecked)
      continue;

    prepare_deferred_method_body(method_symbol);
    if(body.is_not_nil() && body != 0)
    {
      had_template_instantiation = false;
      const std::size_t errors_before =
        get_message_handler().get_message_count(messaget::M_ERROR);
      suppress_elaborate = false;
      try
      {
        convert_function(method_symbol);
        // see the matching erase in the template-instantiation branch
        deferred_typechecking.erase(method_symbol.name);

        // C++14: update struct component type after auto return type
        // deduction.
        if(
          method_symbol.type.id() == ID_code &&
          has_auto(to_code_type(method_symbol.type).return_type()) == false)
        {
          const irep_idt &class_id = method_symbol.type.get(ID_C_member_name);
          if(!class_id.empty())
          {
            symbolt *class_sym = symbol_table.get_writeable(class_id);
            if(class_sym != nullptr)
            {
              struct_union_typet &struct_type =
                to_struct_union_type(class_sym->type);
              for(auto &comp : struct_type.components())
              {
                if(
                  comp.get_name() == method_symbol.name &&
                  comp.type().id() == ID_code &&
                  has_auto(to_code_type(comp.type()).return_type()))
                {
                  to_code_type(comp.type()).return_type() =
                    to_code_type(method_symbol.type).return_type();
                  break;
                }
              }
            }
          }
        }
      }
      catch(int)
      {
        // N5008 [temp.deduct.general]/8, [over.match.general]/3: an
        // UNRECOVERED "no viable function" failure in this ordinary body (a
        // call whose only candidates were function templates all removed by
        // substitution failures) must be diagnosed, not silently swallowed.
        // pending_no_viable_call is set iff such a failure's throw reached
        // here without any intervening (recovering) resolution, so it takes
        // precedence over the unsupported-STL leniency below.
        if(pending_no_viable_call)
        {
          pending_no_viable_call = false;
          error().source_location = pending_no_viable_location;
          error() << "found no match for symbol '"
                  << pending_no_viable_base_name << "'" << messaget::eom;
          method_symbol.value.make_nil();
          continue;
        }
        const bool diagnosed = get_message_handler().get_message_count(
                                 messaget::M_ERROR) != errors_before;
        // A failure inside a template instantiation that committed no
        // diagnostic of its own (it was absorbed on the way) is reported
        // below, and the translation unit fails.
        if(had_template_instantiation && !diagnosed)
          goto tolerated_incomplete_body;
        // N5008 [intro.compliance.general]/2.3: a failure that already
        // committed its diagnostic needs no second one -- the translation
        // unit fails through the error count.  It need not have come from
        // the template instantiation (`g(1); undefined_function();').  The
        // body is kept as for an undiagnosed failure (see below), only the
        // "unsupported construct" message is not added.
        if(had_template_instantiation)
          goto incomplete_body;
        // A failure that already COMMITTED a diagnostic (the error
        // count moved) and did not come through a template
        // instantiation is a genuine rejection: let it propagate so
        // the run ends with CONVERSION ERROR ([intro.compliance.general]/2.3
        // -- the rejects-invalid tests depend on it).
        if(diagnosed)
          throw;
        // The remaining case is a SILENT escape (no committed
        // diagnostic, no template frame): it used to `throw;` out of
        // cpp_typecheckt::typecheck() entirely and hit
        // typecheck_main's silent catch(int) -- reported as SUCCESS
        // over a HALF-CLEANED symbol table (clean_up never ran,
        // class types kept their code-typed method components,
        // [class.mem.general]/5) and symbolic execution crashed
        // pairing a 0-operand initializer against them
        // (cpp14_perfect_forward_struct_arity).  A warned,
        // structurally-sound recovery is strictly better than a
        // silent success.
      tolerated_incomplete_body:
      {
        // The body stays structurally sound but incomplete;
        // that is not a result a verifier may report as SUCCESSFUL:
        // count it as an error so the run ends in CONVERSION ERROR
        // (user-reported Issue 13: the rest of main() was dropped after
        // a failed conversion and the run exited 0 with no properties).
        error().source_location = method_symbol.location;
        error() << "C++ front-end could not fully type-check '"
                << method_symbol.base_name
                << "' (unsupported construct); its body is left "
                << "incomplete, so verification involving it would be "
                << "unsound" << messaget::eom;
      }
      incomplete_body:
      {
        // If the failure left the body STRUCTURALLY broken -- a
        // value-returning function containing a `return` whose
        // operand was lost mid-type-check -- goto conversion's
        // convert_return invariant aborts the whole run
        // (optionst::to_json under the dog-food harness).  Only
        // then drop the body: a bodyless declaration is a havoc
        // stub downstream, no less sound than the incomplete body,
        // and the warning above keeps it auditable.  Bodies that
        // remain structurally sound are kept, as partial
        // verification through them is expected by existing tests.
        const typet &ret_t = to_code_type(method_symbol.type).return_type();
        if(
          ret_t.id() != ID_empty && ret_t.id() != ID_constructor &&
          ret_t.id() != ID_destructor)
        {
          std::function<bool(const irept &)> has_valueless_return =
            [&](const irept &node) -> bool
          {
            if(node.id() == ID_code && node.get(ID_statement) == ID_return)
            {
              const auto &ret_code = static_cast<const code_frontend_returnt &>(
                static_cast<const codet &>(node));
              if(!ret_code.has_return_value())
                return true;
            }
            for(const auto &sub : node.get_sub())
              if(has_valueless_return(sub))
                return true;
            return false;
          };
          if(has_valueless_return(method_symbol.value))
            method_symbol.value.make_nil();
        }
        continue;
      }
      }
    }
  }

  // [temp.inst]/11: "an implementation shall not implicitly instantiate ...
  // a non-virtual member function ... unless such instantiation is required."
  // Members that are odr-used were already moved out of deferred_method_bodies
  // into method_bodies by the function-identifier hook as their referencing
  // bodies were type-checked above (constructors, destructors, virtual members
  // and operators are never deferred in the first place).  As a reachability
  // safety net -- covering references that appeared before a member was
  // deferred, or reference shapes that do not flow through that hook -- emit
  // any still-deferred member that is referenced by an already-converted body,
  // draining transitively, and re-scan to a fixpoint.  Members that no
  // converted body references are left uninstantiated, as the standard
  // requires; this is exactly what lets an unused, ill-formed member of a
  // specialization remain harmless ([temp.inst]/6, /11).
  // the classes of the objects named in converted bodies: an object
  // created by aggregate initialization (`transt tx{p, this}') calls no
  // constructor, yet its destructor is potentially invoked ([class.dtor]/14)
  std::set<irep_idt> objects_of_class;
  std::function<void(const irept &, std::set<irep_idt> &)> gather_referenced =
    [&](const irept &n, std::set<irep_idt> &referenced)
  {
    if(n.id() == ID_symbol)
    {
      const irep_idt id = n.get(ID_identifier);
      if(!id.empty())
        referenced.insert(id);
      const typet &object_type = static_cast<const exprt &>(n).type();
      if(object_type.id() == ID_struct_tag)
        objects_of_class.insert(
          to_struct_tag_type(object_type).get_identifier());
    }
    else if(
      n.id() == ID_side_effect && (n.get(ID_statement) == ID_function_call ||
                                   n.get(ID_statement) == ID_temporary_object))
    {
      // a call returning a class prvalue, or a temporary, materializes an
      // object whose destructor is potentially invoked ([class.dtor]/14,
      // [class.temporary]/2) -- `make(...).member' names no variable of
      // the class, and goto conversion destroys the temporary
      const typet &object_type = static_cast<const exprt &>(n).type();
      if(object_type.id() == ID_struct_tag)
        objects_of_class.insert(
          to_struct_tag_type(object_type).get_identifier());
    }
    for(const auto &s : n.get_sub())
      gather_referenced(s, referenced);
    for(const auto &ns : n.get_named_sub())
      gather_referenced(ns.second, referenced);
  };

  while(!deferred_method_bodies.empty() || !deferred_typechecking.empty())
  {
    std::set<irep_idt> referenced;
    for(const auto &s : symbol_table.symbols)
    {
      // Only converted (reachable) bodies count as references; a body still
      // parked in deferred_method_bodies is not itself instantiated, so its
      // references must not keep other members alive ([temp.inst]/11).
      if(
        s.second.type.id() == ID_code && s.second.value.is_not_nil() &&
        s.second.value.id() != ID_cpp_not_typechecked &&
        deferred_method_bodies.find(s.first) == deferred_method_bodies.end())
      {
        // This runs in every round of every call, over all bodies; a body
        // that is still the tree gathered before (kept shared in the
        // cache) is not walked again.
        gathered_referencest &cached = gathered_references[s.first];
        if(&cached.value.read() != &s.second.value.read())
        {
          std::set<irep_idt> body_referenced;
          std::set<irep_idt> body_objects;
          objects_of_class.swap(body_objects);
          gather_referenced(s.second.value, body_referenced);
          objects_of_class.swap(body_objects);
          cached.value = s.second.value;
          cached.referenced.assign(
            body_referenced.begin(), body_referenced.end());
          cached.objects_of_class.assign(
            body_objects.begin(), body_objects.end());
        }
        referenced.insert(cached.referenced.begin(), cached.referenced.end());
        objects_of_class.insert(
          cached.objects_of_class.begin(), cached.objects_of_class.end());
      }
    }

    std::vector<irep_idt> to_emit;

    // [class.dtor]/14: a destructor is *potentially invoked* when an object of
    // its class is created (e.g. at the end of a block or full-expression for
    // an automatic or temporary object).  Destructor calls for such objects
    // are synthesised later, during goto-conversion, so they are not visible
    // as references in the type-checked bodies scanned above.  Recover that
    // odr-use from the type system: a class's destructor is required exactly
    // when the class is constructed, i.e. when one of its constructors is
    // odr-used.  Collect the classes whose constructors are referenced.
    std::set<irep_idt> constructed_classes = objects_of_class;
    for(const irep_idt &r : referenced)
    {
      const symbolt *rs = symbol_table.lookup(r);
      if(
        rs != nullptr && rs->type.id() == ID_code &&
        to_code_type(rs->type).return_type().id() == ID_constructor)
      {
        const irep_idt cls = rs->type.get(ID_C_member_name);
        if(!cls.empty())
          constructed_classes.insert(cls);
      }
    }

    for(const auto &d : deferred_method_bodies)
    {
      bool required = referenced.count(d.first) != 0;
      if(!required)
      {
        // Odr-used as a constructor member-initializer target.  A synthesized
        // (implicitly-defined or explicitly-defaulted) constructor lowers its
        // base/member subobject initializer to a class-name constructor call
        // that is resolved to the concrete overload only during goto
        // conversion, so the callee is not visible to the symbol-reference
        // scan above.  typecheck_member_initializer records the resolved
        // callee, so honour that here ([temp.inst]/4: an odr-used implicitly-
        // instantiated member must be instantiated).
        if(odr_used_by_member_initializer.count(d.first) != 0)
          required = true;
      }
      if(!required)
      {
        // A deferred destructor of a constructed class is potentially
        // invoked and must be instantiated ([class.dtor]/14, [temp.inst]/4).
        const symbolt *ds = symbol_table.lookup(d.first);
        if(
          ds != nullptr && ds->type.id() == ID_code &&
          to_code_type(ds->type).return_type().id() == ID_destructor &&
          constructed_classes.count(ds->type.get(ID_C_member_name)) != 0)
          required = true;
      }
      if(required)
        to_emit.push_back(d.first);
    }

    // The same reachability rule for members still parked in
    // deferred_typechecking (declared in a template scope, body never
    // type-checked): a converted body that names one odr-uses it
    // ([temp.inst]/4).  Overload resolution reaches such a member as an
    // already-instantiated SYMBOL candidate -- unlike the template
    // candidate path, which instantiates and queues -- so a member
    // selected that way could stay bodiless and become a havoc stub.
    // libstdc++'s `shared_ptr<const _NFA>(shared_ptr<_NFA>&&)`,
    // odr-used by _Compiler::_M_get_nfa's `return std::move(_M_nfa)`,
    // had a body in one candidate order and none in the other.
    std::vector<symbolt *> to_queue;
    for(const irep_idt &id : deferred_typechecking)
    {
      if(
        referenced.count(id) == 0 &&
        odr_used_by_member_initializer.count(id) == 0)
        continue;
      symbolt *sym = symbol_table.get_writeable(id);
      if(
        sym == nullptr || sym->value.is_nil() ||
        sym->value.id() == ID_cpp_not_typechecked ||
        methods_seen.count(id) != 0)
        continue;
      to_queue.push_back(sym);
    }
    for(symbolt *sym : to_queue)
      add_method_body(sym);

    // Remaining deferred members are referenced by no converted body:
    // do not instantiate them ([temp.inst]/11).
    if(to_emit.empty() && method_bodies.empty())
      break;

    for(const auto &id : to_emit)
    {
      auto it = deferred_method_bodies.find(id);
      if(it != deferred_method_bodies.end())
      {
        method_bodies.push_back(std::move(it->second));
        deferred_method_bodies.erase(it);
      }
    }

    // Process the just-emitted members plus any methods added as side
    // effects.  The function-identifier hook may move further deferred
    // members into method_bodies here; the enclosing loop re-scans to a
    // fixpoint to pick up anything it misses.
    while(!method_bodies.empty())
    {
      method_bodyt &method_body = *method_bodies.begin();
      symbolt &method_symbol = *method_body.method_symbol;

      // as in the main drain: a speculatively instantiated candidate is
      // converted only once something converted refers to it
      if(speculative_instances.count(method_symbol.name) != 0)
      {
        held_back_bodies.push_back(method_body);
        method_bodies.erase(method_bodies.begin());
        continue;
      }

      template_map.swap(method_body.template_map);
      instantiation_stack.swap(method_body.instantiation_stack);
      // restored at the end of this iteration (any exit)
      const body_lookup_limitst lookup_limits{*this, method_body};

      method_bodies.erase(method_bodies.begin());

      // Per [temp.variadic]/5: set pack_size_map for empty
      // variadic function template parameters.
      {
        const irept &c_tmpl = method_symbol.type.find(ID_C_template);
        if(c_tmpl.is_not_nil())
        {
          for(const auto &p :
              static_cast<const template_typet &>(c_tmpl).template_parameters())
          {
            if(p.get_bool(ID_ellipsis))
            {
              irep_idt pid = p.type().get(ID_identifier);
              if(
                !pid.empty() &&
                template_map.type_map.find(pid) == template_map.type_map.end())
                template_map.set_pack_size(pid, 0);
            }
          }
        }
      }

      exprt &body = method_symbol.value;
      if(body.id() == ID_cpp_not_typechecked)
        continue;

      // [temp.inst]/4 + [temp.variadic]/9,16: identical preprocessing to the
      // main drain above -- restore the function-template map and expand the
      // replicated parameter-pack uses.  A member function template instance
      // drained here (e.g. requeued by the member-initializer odr-use
      // tracking) previously skipped this and failed to convert, silently
      // losing its body.
      prepare_deferred_method_body(method_symbol);

      if(body.is_not_nil() && body != 0)
      {
        const std::size_t errors_before =
          get_message_handler().get_message_count(messaget::M_ERROR);
        try
        {
          convert_function(method_symbol);
          // see the matching erase in typecheck_method_bodies
          deferred_typechecking.erase(method_symbol.name);
        }
        catch(...)
        {
          // The member is referenced by a converted body: without its own
          // body the program would be verified with the calls havocked.
          // Fail the translation unit, as the drain above does (its errors
          // used to be discarded here).
          if(
            get_message_handler().get_message_count(messaget::M_ERROR) ==
            errors_before)
          {
            error().source_location = method_symbol.location;
            error() << "C++ front-end could not fully type-check '"
                    << method_symbol.base_name << "' (unsupported construct)"
                    << messaget::eom;
          }
        }
      }
    }
  }

  old_instantiation_stack.swap(instantiation_stack);
}

bool cpp_typecheckt::convert_deferred_method_now(const irep_idt &identifier)
{
  if(functions_being_typechecked.count(identifier) != 0)
    return false;

  // find the queued entry (lazy map first, then the drain queue); a queued
  // symbol still carries its PARSED body (value.id() == ID_code without a
  // code type), a converted one a body typed with its code type
  std::optional<method_bodyt> entry;
  auto d_it = deferred_method_bodies.find(identifier);
  if(d_it != deferred_method_bodies.end())
  {
    if(
      d_it->second.method_symbol == nullptr ||
      d_it->second.method_symbol->value.type().id() == ID_code)
    {
      return false;
    }
    entry = std::move(d_it->second);
    deferred_method_bodies.erase(d_it);
  }
  else
  {
    for(auto it = method_bodies.begin(); it != method_bodies.end(); ++it)
    {
      if(it->method_symbol->name == identifier)
      {
        if(
          it->method_symbol == nullptr ||
          it->method_symbol->value.type().id() == ID_code)
        {
          return false;
        }
        entry = std::move(*it);
        method_bodies.erase(it);
        break;
      }
    }
  }
  if(!entry.has_value())
    return false;

  symbolt *method_symbol = entry->method_symbol;

  // Convert under the entry's recorded template map and instantiation
  // stack, exactly as the deferred drain would ([temp.inst]/5: the
  // specialization's definition is instantiated because its existence
  // affects the semantics -- here, a constant expression needs its value).
  // On failure the parsed body is restored and the entry re-queued, so the
  // drain converts (and diagnoses) it as if this attempt had not happened;
  // the enclosing evaluation treats the call as non-constant.
  const exprt saved_body = method_symbol->value;
  bool converted = false;
  {
    cpp_saved_template_mapt saved_map(template_map);
    template_map = entry->template_map;
    instantiation_stack.swap(entry->instantiation_stack);
    // the body's own lookup context, as in the drain
    const body_lookup_limitst lookup_limits{*this, *entry};
    const std::size_t errors_before =
      get_message_handler().get_message_count(messaget::M_ERROR);
    const unsigned saved_verbosity = get_message_handler().get_verbosity();
    get_message_handler().set_verbosity(0);
    try
    {
      prepare_deferred_method_body(*method_symbol);
      if(method_symbol->value.is_not_nil())
        convert_function(*method_symbol);
      converted = method_symbol->value.type().id() == ID_code;
    }
    catch(...)
    {
    }
    get_message_handler().set_verbosity(saved_verbosity);
    get_message_handler().set_message_count(messaget::M_ERROR, errors_before);
    instantiation_stack.swap(entry->instantiation_stack);
  }
  if(!converted)
  {
    method_symbol->value = saved_body;
    method_bodies.push_back(std::move(*entry));
  }
  return converted;
}

std::set<irep_idt>
cpp_typecheckt::referenced_identifiers(const std::set<irep_idt> &candidates)
{
  // references hide in named sub-trees too (a temporary object's
  // `#initializer' holds its constructor call), so walk the whole tree.
  // This runs once per round of the method-body drain, over every symbol:
  // a value that is still the tree it was last scanned as (kept shared in
  // the cache) is not walked again; the identifiers it refers to are
  // remembered.
  std::set<irep_idt> referenced;
  std::function<void(const irept &, std::set<irep_idt> &)> scan =
    [&](const irept &n, std::set<irep_idt> &ids)
  {
    if(n.id() == ID_symbol)
      ids.insert(n.get(ID_identifier));
    for(const auto &sub : n.get_sub())
      scan(sub, ids);
    for(const auto &ns : n.get_named_sub())
      scan(ns.second, ids);
  };
  for(const auto &entry : symbol_table.symbols)
  {
    const symbolt &sym = entry.second;
    if(sym.value.is_nil() || candidates.count(sym.name) != 0)
      continue;
    auto &cached = held_back_reference_cache[sym.name];
    if(&cached.first.read() != &sym.value.read())
    {
      std::set<irep_idt> ids;
      scan(sym.value, ids);
      cached.first = sym.value;
      cached.second.assign(ids.begin(), ids.end());
    }
    for(const auto &id : cached.second)
    {
      if(candidates.count(id) != 0)
        referenced.insert(id);
    }
  }
  return referenced;
}

/// Move every held-back speculative body that some converted body (or
/// initializer) now refers to back onto the work list.
/// \return whether any body was released
bool cpp_typecheckt::release_referenced_held_back_bodies()
{
  if(held_back_bodies.empty())
    return false;

  std::set<irep_idt> held;
  for(const auto &mb : held_back_bodies)
    held.insert(mb.method_symbol->name);

  const std::set<irep_idt> referenced = referenced_identifiers(held);

  bool released = false;
  for(auto it = held_back_bodies.begin(); it != held_back_bodies.end();)
  {
    if(referenced.count(it->method_symbol->name) != 0)
    {
      speculative_instances.erase(it->method_symbol->name);
      method_bodies.push_back(*it);
      it = held_back_bodies.erase(it);
      released = true;
    }
    else
      ++it;
  }
  return released;
}

/// End of type checking: a speculative instance nothing refers to is not
/// instantiated ([temp.inst]/11); it stays a bodyless declaration.
void cpp_typecheckt::drop_unreferenced_held_back_bodies()
{
  for(auto &mb : held_back_bodies)
  {
    debug() << "not instantiating the body of the unselected candidate '"
            << mb.method_symbol->name << "'" << eom;
    mb.method_symbol->value.make_nil();
  }
  held_back_bodies.clear();
}

/// N5008 [temp.inst]/4, [temp.spec.partial.match]: bind the template
/// parameters of the class template instance \p class_sym in \p map -- the
/// recorded arguments positionally, then the deduction-time pack bindings
/// persisted on the instance (\#spec_template_packs; a partial
/// specialization's non-trailing or multiple packs cannot be recovered from
/// the flat argument list), non-overriding.  Used wherever a member of the
/// instance is type-checked outside the instance's own instantiation: the
/// deferred method-body drain, and the deduction of a member function
/// template's arguments at a call (`function<int(int, int)> f = add` with
/// the constructor template's default argument naming `_ArgTypes...`).
void cpp_typecheckt::bind_class_instance_parameters(
  const symbolt &class_sym,
  template_mapt &map)
{
  if(
    class_sym.type.find(ID_C_template).is_nil() ||
    class_sym.type.find(ID_C_template_arguments).is_nil())
  {
    return;
  }
  map.build(
    static_cast<const template_typet &>(class_sym.type.find(ID_C_template)),
    static_cast<const cpp_template_args_tct &>(
      class_sym.type.find(ID_C_template_arguments)));
  // N5008 [temp.spec.partial.match]: for an instance of a PARTIAL
  // specialization the parameters were bound by deduction against
  // the argument pattern; the positional build above cannot
  // reconstruct pack bindings (`pf<Op, index_sequence<Idx...>>`'s
  // non-type `Idx`).  Replay the deduction-time bindings persisted
  // on the class symbol (#spec_template_packs), non-overriding --
  // mirroring resolve()'s scope-walk replay.
  const irept &bindings = class_sym.type.find(irep_idt{"#spec_template_packs"});
  for(const auto &entry : bindings.get_sub())
  {
    const irep_idt pid = entry.get(ID_identifier);
    if(pid.empty())
      continue;
    if(entry.id() == irep_idt{"pack_types"})
    {
      if(map.pack_size_map.find(pid) != map.pack_size_map.end())
        continue;
      std::vector<typet> elems;
      for(const auto &t : entry.get_sub())
        elems.push_back(static_cast<const typet &>(t));
      map.set_pack_size(pid, elems.size());
      if(!elems.empty())
      {
        if(elems.size() == 1)
          map.type_map.emplace(pid, elems.front());
        map.pack_args_map[pid] = std::move(elems);
      }
    }
    else if(entry.id() == irep_idt{"pack_exprs"})
    {
      if(map.pack_size_map.find(pid) != map.pack_size_map.end())
        continue;
      std::vector<exprt> vals;
      for(const auto &v : entry.get_sub())
        vals.push_back(static_cast<const exprt &>(v));
      map.set_pack_size(pid, vals.size());
      if(!vals.empty())
      {
        if(vals.size() == 1)
          map.expr_map.emplace(pid, vals.front());
        map.pack_expr_map[pid] = std::move(vals);
      }
    }
    else if(entry.id() == irep_idt{"scalar_type"})
    {
      if(
        !entry.get_sub().empty() &&
        map.type_map.find(pid) == map.type_map.end())
      {
        map.type_map.emplace(
          pid, static_cast<const typet &>(entry.get_sub().front()));
      }
    }
    else if(entry.id() == irep_idt{"scalar_expr"})
    {
      if(
        !entry.get_sub().empty() &&
        map.expr_map.find(pid) == map.expr_map.end())
      {
        map.expr_map.emplace(
          pid, static_cast<const exprt &>(entry.get_sub().front()));
      }
    }
  }
}

void cpp_typecheckt::odr_use_deferred_method(const irep_idt &identifier)
{
  auto it = deferred_method_bodies.find(identifier);
  if(it == deferred_method_bodies.end())
    return;
  method_bodies.push_back(std::move(it->second));
  deferred_method_bodies.erase(it);
  if(odr_use_log != nullptr)
    odr_use_log->push_back(identifier);
}

void cpp_typecheckt::undo_odr_uses(const std::vector<irep_idt> &identifiers)
{
  for(auto id_it = identifiers.rbegin(); id_it != identifiers.rend(); ++id_it)
  {
    // the queued entry, unless the drain has taken it already
    for(auto it = method_bodies.rbegin(); it != method_bodies.rend(); ++it)
    {
      if(it->method_symbol->name == *id_it)
      {
        deferred_method_bodies.emplace(*id_it, std::move(*it));
        method_bodies.erase(std::next(it).base());
        break;
      }
    }
  }
}

void cpp_typecheckt::add_method_body(symbolt *_method_symbol)
{
#ifdef DEBUG
  std::cout << "add_method_body: " << _method_symbol->name << '\n';
#endif
  // Converting a method body might add method bodies for methods that we have
  // already analyzed. Adding the same method more than once causes duplicated
  // symbol prefixes, therefore we have to keep track.
  if(methods_seen.insert(_method_symbol->name).second)
  {
    // If this method was deferred (its class is a template instance and
    // the method body wasn't type-checked during class instantiation),
    // the current template_map may not contain the class template
    // parameters. Build them from the class symbol so that names like
    // _Alloc inside the method body resolve correctly.
    template_mapt method_map = template_map;
    {
      const irep_idt &class_id = _method_symbol->type.get(ID_C_member_name);
      if(!class_id.empty())
      {
        const symbolt *class_sym = symbol_table.lookup(class_id);
        if(
          class_sym != nullptr &&
          class_sym->type.find(ID_C_template).is_not_nil() &&
          class_sym->type.find(ID_C_template_arguments).is_not_nil())
        {
          bind_class_instance_parameters(*class_sym, method_map);
        }
        // N5008 [basic.scope.temp]/2 + [temp.mem]: a member of a member class
        // template of a class template is in the scope of BOTH templates;
        // its body may name the ENCLOSING template's parameters
        // (`Outer<T, N>::Inner<U>::g() { return k + N; }`).  Only the
        // innermost instance's parameters were bound above, so `N` (or
        // `T` used as an expression) resolved to an unbound template
        // parameter and the body was dropped ("could not fully
        // type-check").  Bind every enclosing class-template instance's
        // parameters as well, innermost first (an inner binding is not
        // overridden: a parameter is only unbound if no inner instance
        // bound it).
        if(class_sym != nullptr)
        {
          auto scope_it = cpp_scopes.id_map.find(class_id);
          if(scope_it != cpp_scopes.id_map.end() && scope_it->second)
          {
            for(cpp_scopet *enclosing =
                  &(static_cast<cpp_scopet *>(scope_it->second)->get_parent());
                !enclosing->is_root_scope();
                enclosing = &enclosing->get_parent())
            {
              if(!enclosing->is_class())
                continue;
              const symbolt *enclosing_sym =
                symbol_table.lookup(enclosing->identifier);
              if(
                enclosing_sym == nullptr ||
                enclosing_sym->type.find(ID_C_template).is_nil() ||
                enclosing_sym->type.find(ID_C_template_arguments).is_nil())
                continue;
              method_map.build(
                static_cast<const template_typet &>(
                  enclosing_sym->type.find(ID_C_template)),
                static_cast<const cpp_template_args_tct &>(
                  enclosing_sym->type.find(ID_C_template_arguments)));
            }
          }
        }
      }
    }
    bool defer = false;
    {
      const irep_idt &class_id = _method_symbol->type.get(ID_C_member_name);
      if(!class_id.empty())
      {
        const symbolt *class_sym = symbol_table.lookup(class_id);
        bool is_template_instance =
          class_sym != nullptr &&
          class_sym->type.find(ID_C_template_arguments).is_not_nil();
        // N5008 [temp.inst]/3.1: instantiating a class template
        // specialization instantiates the DECLARATIONS of its member
        // classes' members, not their definitions -- the members of a member
        // class of an instance (libstdc++'s vector<_Tp>::_Temporary_value)
        // are deferred alike; instantiating their bodies with the class's
        // arguments still incomplete dropped them (memory_resource's
        // vector<_BigBlock>)
        if(class_sym != nullptr && !is_template_instance)
        {
          const auto scope_it = cpp_scopes.id_map.find(class_id);
          const cpp_scopet *scope =
            scope_it == cpp_scopes.id_map.end() || !scope_it->second->is_scope
              ? nullptr
              : static_cast<const cpp_scopet *>(scope_it->second);
          while(scope != nullptr && !is_template_instance &&
                !scope->is_root_scope())
          {
            const cpp_scopet &parent = scope->get_parent();
            if(!parent.is_class())
              break;
            const symbolt *enclosing = symbol_table.lookup(parent.identifier);
            is_template_instance =
              enclosing != nullptr &&
              enclosing->type.find(ID_C_template_arguments).is_not_nil();
            scope = &parent;
          }
        }
        if(is_template_instance)
        {
          // N5008 [temp.inst]/11: "an implementation shall not implicitly
          // instantiate ... a non-virtual member function ... unless such
          // instantiation is required."  Only *virtual* members are the
          // permitted-eager carve-out (second sentence of /11); every other
          // member -- ordinary methods, operators and the special members
          // (constructors, destructors, assignment) -- is deferred and pulled
          // in only when odr-used.  Constructor odr-use is visible as a call
          // in the type-checked body; destructor odr-use for automatic and
          // temporary objects is recovered in typecheck_method_bodies() from
          // the constructed-class set ([class.dtor]/14).
          bool is_virtual = _method_symbol->type.get_bool(ID_C_is_virtual);
          if(!is_virtual)
            defer = true;
          // That includes members with an undeduced auto return type.
          // N5008 [dcl.spec.auto.general]/15 with [temp.inst]/11: return
          // type deduction happens when the definition is instantiated, and
          // that is only when the member is used; the call that needs the
          // type converts it then (convert_deferred_method_now, from
          // typecheck_method_application / typecheck_side_effect_function_
          // call).  Converting it eagerly here evaluated its body while the
          // class -- or, for a CRTP base such as view_interface<Derived>,
          // the derived class being instantiated -- was still incomplete,
          // and constraint values computed against it were kept
          // (cpp20_auto_member_of_base_instantiated_before_derived_is_
          // complete).
        }
      }
    }

    // N5008 [dcl.fct.def.default]/5: a non-user-provided defaulted function
    // (implicitly declared, or explicitly defaulted on its first
    // declaration) is implicitly defined only when it is odr-used; a
    // virtual one is odr-used if it is not pure ([basic.def.odr]/8) and is
    // converted eagerly.  Defining an unused one instantiates what its
    // definition uses: an unused implicit default constructor of a class
    // with a unique_ptr<incomplete> member (libstdc++'s chrono::time_zone)
    // instantiated the deleter for the incomplete type.  Destructors stay
    // eager: their implicit invocations ([class.dtor]/14) are added by goto
    // conversion, after the drain that finds odr-uses.
    {
      const typet &method_type = _method_symbol->type;
      if(
        !method_type.get_bool(ID_C_is_virtual) &&
        to_code_type(method_type).return_type().id() != ID_destructor &&
        (method_type.get_bool("#is_implicit_ctor") ||
         method_type.get_bool("#explicitly_defaulted")))
      {
        defer = true;
        odr_use_defined_defaulted_members.insert(_method_symbol->name);
      }
    }

    // a hidden friend of a class template specialization, [temp.inst]/5
    if(
      defining_friend_of_template_instance &&
      _method_symbol->type.get(ID_C_member_name).empty() &&
      !has_auto(_method_symbol->type))
    {
      defer = true;
    }

    method_bodyt body{_method_symbol, method_map, instantiation_stack};
    // N5008 [class.mem.general]/9.1, [basic.lookup.unqual]/4: the body of a
    // member function defined in a class that is not a template
    // (specialization) sees the namespace-scope declarations that precede
    // the class, not later ones (see lookup_source_limit); templates bind
    // their dependent names at the point of instantiation
    // ([temp.dep.candidate]), so they are left alone
    if(
      instantiation_stack.empty() && method_map.type_map.empty() &&
      method_map.expr_map.empty() &&
      !is_constexpr_function(_method_symbol->name) &&
      _method_symbol->type.find("#fn_template_type").is_nil())
    {
      body.limit_lookup_to_source_order = true;
    }
    // N5008 [temp.res.general]/1, [temp.dep.candidate]/1: their ordinary
    // unqualified lookup, though, finds only the declarations visible at the
    // template definition (see ordinary_lookup_source_limit)
    else if(!is_constexpr_function(_method_symbol->name))
      body.limit_ordinary_lookup_to_definition = true;
    if(defer)
      deferred_method_bodies.emplace(_method_symbol->name, std::move(body));
    else
      method_bodies.push_back(std::move(body));
  }
#ifdef DEBUG
  else
    std::cout << "  already exists\n";
#endif
}
