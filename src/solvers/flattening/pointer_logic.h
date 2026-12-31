/*******************************************************************\

Module: Pointer Logic

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// Pointer Logic

#ifndef CPROVER_SOLVERS_FLATTENING_POINTER_LOGIC_H
#define CPROVER_SOLVERS_FLATTENING_POINTER_LOGIC_H

#include <util/expr.h>
#include <util/mp_arith.h>
#include <util/numbering.h>

#include <functional>

class namespacet;
class pointer_typet;

/// Build the expression that a counterexample trace shows for a pointer of
/// \p type with byte offset \p offset into the object numbered \p object.
/// \ref pointer_logict, which the SAT and SMT2 back ends use, and the
/// incremental SMT2 back end both number the NULL object 0 and the invalid
/// object 1.
/// \param object: the number of the object
/// \param offset: the byte offset into the object
/// \param type: the type of the pointer
/// \param object_expr: returns the object with a given number other than 0 or
///   1, or nullptr if no object has that number
/// \param ns: namespace
/// \return the NULL pointer, the NULL pointer plus \p offset, `INVALID`,
///   `INVALID-<object>` if no object has number \p object, or the address of
///   the part of the object at \p offset
exprt pointer_expr_for_object(
  const mp_integer &object,
  const bytest &offset,
  const pointer_typet &type,
  const std::function<const exprt *(const mp_integer &)> &object_expr,
  const namespacet &ns);

class pointer_logict
{
public:
  // this numbers the objects
  numberingt<exprt, irep_hash> objects;

  struct pointert
  {
    mp_integer object;
    bytest offset;

    pointert(mp_integer _obj, bytest _off)
      : object(std::move(_obj)), offset(std::move(_off))
    {
    }
  };

  /// Convert an (object,offset) pair to an expression
  exprt pointer_expr(
    const pointert &pointer,
    const pointer_typet &type) const;

  /// Convert an (object,0) pair to an expression
  exprt pointer_expr(const mp_integer &object, const pointer_typet &type) const;

  ~pointer_logict();
  explicit pointer_logict(const namespacet &_ns);

  mp_integer add_object(const exprt &expr);

  /// \return number of NULL object
  const mp_integer &get_null_object() const
  {
    return null_object;
  }

  /// \return number of INVALID object
  const mp_integer &get_invalid_object() const
  {
    return invalid_object;
  }

  bool is_dynamic_object(const exprt &expr) const;

  void get_dynamic_objects(std::vector<mp_integer> &objects) const;

protected:
  const namespacet &ns;
  mp_integer null_object, invalid_object;
};

#endif // CPROVER_SOLVERS_FLATTENING_POINTER_LOGIC_H
