int __VERIFIER_nondet_int(void);

int main() {
  struct
  {
    int a, b;
  } s, q = {__VERIFIER_nondet_int(), __VERIFIER_nondet_int()};

  s=q;

  assert(s.a==q.a);
}
