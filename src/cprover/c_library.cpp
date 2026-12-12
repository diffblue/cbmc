/*******************************************************************\

Module: C Library Models

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// C Library Models

#include "c_library.h"

#include <util/symbol.h>

#include <goto-programs/goto_model.h>

#include <ansi-c/cprover_library.h>
#include <ansi-c/goto-conversion/link_to_library.h>

// The name of the file given to the models, which is used to recognize them.
#define C_LIBRARY_FILE "<cprover-c-library>"

// The functions below use uninitialized local variables to obtain
// nondeterministic values.
static const cprover_library_entryt c_library[] = {
  // environment
  {"getenv", R"(
char *getenv(const char *name)
{
  int found;
  if(!found)
    return 0;
  // a fresh object, which cannot alias any object of the program
  __CPROVER_size_t size;
  __CPROVER_assume(size >= 1);
  char *result = __CPROVER_allocate(size, 0);
  __CPROVER_assume(__CPROVER_is_cstring(result));
  return result;
})"},
  // input
  {"fgets", R"(
char *fgets(char *s, int n, void *stream)
{
  int failed, length;
  char first;
  if(failed || n <= 0)
    return 0;
  // a string of at most n-1 characters is written
  __CPROVER_assume(0 <= length && length < n);
  s[0] = first;
  s[length] = 0;
  return s;
})"},
  {"fread", R"(
__CPROVER_size_t fread(
  void *ptr,
  __CPROVER_size_t size,
  __CPROVER_size_t nmemb,
  void *stream)
{
  __CPROVER_size_t items;
  char first;
  __CPROVER_assume(items <= nmemb);
  if(items != 0 && size != 0)
    ((char *)ptr)[0] = first;
  return items;
})"},
  // strings
  {"strlen", R"(
__CPROVER_size_t strlen(const char *s)
{
  __CPROVER_size_t length = __CPROVER_cstrlen(s);
  // the terminating zero is within the object
  __CPROVER_assume(__CPROVER_r_ok(s + length, 1));
  return length;
})"},
  {"strchr", R"(
char *strchr(const char *s, int c)
{
  char *result;
  int found;
  if(!found)
    return 0;
  // a readable character of the string
  __CPROVER_assume(
    __CPROVER_same_object(result, s) && __CPROVER_r_ok(result, 1));
  return result;
})"},
  {"strstr", R"(
char *strstr(const char *haystack, const char *needle)
{
  char *result;
  int found;
  if(!found)
    return 0;
  // a readable character of the string
  __CPROVER_assume(
    __CPROVER_same_object(result, haystack) && __CPROVER_r_ok(result, 1));
  return result;
})"},
  {"strcspn", R"(
__CPROVER_size_t strcspn(const char *s, const char *reject)
{
  __CPROVER_size_t result;
  // at most the length of the string, hence, within the object
  __CPROVER_assume(result <= __CPROVER_cstrlen(s));
  __CPROVER_assume(__CPROVER_r_ok(s + result, 1));
  return result;
})"},
  {"strcpy", R"(
char *strcpy(char *dst, const char *src)
{
  // the string ends where the source ends
  __CPROVER_size_t length = __CPROVER_cstrlen(src);
  dst[length] = 0;
  return dst;
})"},
  {"snprintf", R"(
int snprintf(char *s, __CPROVER_size_t n, const char *format, ...)
{
  int result;
  char first;
  __CPROVER_size_t length;
  if(n != 0)
  {
    // a string of at most n-1 characters is written
    __CPROVER_assume(length < n);
    s[0] = first;
    s[length] = 0;
  }
  return result;
})"},
  {"sprintf", R"(
int sprintf(char *s, const char *format, ...)
{
  int result;
  char first;
  __CPROVER_size_t length;
  s[0] = first;
  s[length] = 0;
  return result;
})"},
  // searching
  {"bsearch", R"(
void *bsearch(
  const void *key,
  const void *base,
  __CPROVER_size_t nmemb,
  __CPROVER_size_t size,
  int (*compar)(const void *, const void *))
{
  char *result;
  int found;
  if(!found || nmemb == 0)
    return 0;
  // one of the elements of the array
  __CPROVER_assume(
    __CPROVER_same_object(result, base) && __CPROVER_r_ok(result, size));
  return result;
})"},
  {nullptr, nullptr}};

static void c_library_factory(
  const std::set<irep_idt> &functions,
  const symbol_tablet &symbol_table,
  symbol_tablet &dest_symbol_table,
  message_handlert &message_handler)
{
  const std::string prologue = "#line 1 \"" C_LIBRARY_FILE "\"\n";
  const auto text =
    get_cprover_library_text(functions, symbol_table, c_library, prologue);
  add_library(text, dest_symbol_table, message_handler);
}

void add_c_library(goto_modelt &goto_model, message_handlert &message_handler)
{
  link_to_library(goto_model, message_handler, c_library_factory);
}

bool is_c_library_function(const symbolt &symbol)
{
  return symbol.location.get_file() == C_LIBRARY_FILE;
}
