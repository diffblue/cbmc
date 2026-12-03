/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@cs.cmu.edu

\*******************************************************************/


#ifndef CPROVER_CPP_CPP_STORAGE_SPEC_H
#define CPROVER_CPP_CPP_STORAGE_SPEC_H

#include <util/source_location.h>

class typet;

class cpp_storage_spect:public irept
{
public:
  cpp_storage_spect():irept(ID_cpp_storage_spec)
  {
  }

  explicit cpp_storage_spect(const typet &type)
  {
    read(type);
  }

  source_locationt &location()
  {
    return static_cast<source_locationt &>(add(ID_C_source_location));
  }

  const source_locationt &location() const
  {
    return static_cast<const source_locationt &>(find(ID_C_source_location));
  }

  bool is_static()       const { return get_bool(ID_static); }
  bool is_extern()       const { return get_bool(ID_extern); }
  bool is_auto()         const { return get_bool(ID_auto); }
  bool is_register()     const { return get_bool(ID_register); }
  bool is_mutable()      const { return get_bool(ID_mutable); }
  bool is_thread_local() const { return get_bool(ID_thread_local); }
  bool is_asm()          const { return get_bool(ID_asm); }
  bool is_weak() const
  {
    return get_bool(ID_weak);
  }
  bool is_constexpr() const
  {
    return get_bool(ID_constexpr);
  }
  /// N5008 [dcl.constinit]: the variable has constant initialization; unlike
  /// constexpr, constinit does not make it const.
  bool is_constinit() const
  {
    return get_bool(ID_constinit);
  }
  /// The target of GCC's __attribute__((alias("target"))), or empty.
  const irep_idt &alias() const
  {
    return get(ID_alias);
  }

  void set_static()       { set(ID_static, true); }
  void set_extern()       { set(ID_extern, true); }
  void set_auto()         { set(ID_auto, true); }
  void set_register()     { set(ID_register, true); }
  void set_mutable()      { set(ID_mutable, true); }
  void set_thread_local() { set(ID_thread_local, true); }
  void set_asm()          { set(ID_asm, true); }
  void set_weak()
  {
    set(ID_weak, true);
  }
  void set_constexpr()
  {
    set(ID_constexpr, true);
  }
  void set_constinit()
  {
    set(ID_constinit, true);
  }
  void set_alias(const irep_idt &target)
  {
    set(ID_alias, target);
  }

  bool is_empty() const
  {
    return !is_static() && !is_extern() && !is_auto() && !is_register() &&
           !is_mutable() && !is_thread_local() && !is_asm() && !is_weak() &&
           !is_constexpr() && !is_constinit() && alias().empty();
  }

  cpp_storage_spect &operator|=(const cpp_storage_spect &other)
  {
    if(other.is_static())
      set_static();
    if(other.is_extern())
      set_extern();
    if(other.is_auto())
      set_auto();
    if(other.is_register())
      set_register();
    if(other.is_mutable())
      set_mutable();
    if(other.is_thread_local())
      set_thread_local();
    if(other.is_asm())
      set_asm();
    if(other.is_weak())
      set_weak();
    if(other.is_constexpr())
      set_constexpr();
    if(other.is_constinit())
      set_constinit();
    if(!other.alias().empty())
      set_alias(other.alias());

    return *this;
  }

private:
  void read(const typet &type);
};

#endif // CPROVER_CPP_CPP_STORAGE_SPEC_H
