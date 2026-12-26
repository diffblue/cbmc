// The pattern of gnulib's gl_list.h: an opaque list type, whose struct each
// implementation file completes differently, and inline functions that
// dispatch via a table of function pointers at the start of the struct.
typedef struct impl *list_t;

struct vtable
{
  int (*size)(list_t);
};

struct impl_base
{
  const struct vtable *vt;
};

typedef struct
{
  list_t list;
  int position;
} iterator_t;

#ifndef LIST_TYPES_ONLY
inline int list_size(list_t l)
{
  return ((const struct impl_base *)l)->vt->size(l);
}

inline iterator_t list_iterator(list_t l)
{
  iterator_t it = {l, 0};
  return it;
}
#endif

list_t array_list_create(void);
int array_list_size(list_t l);
list_t linked_list_create(void);
int linked_list_size(list_t l);
