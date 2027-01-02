// Linked before main.c: declares twice without a prototype, and the
// initializer of twice_address refers to that declaration.
int twice();
int (*twice_address)() = twice;
