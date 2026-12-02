extern "C" int t(int x) { return x + 1; }
extern "C" int a(int x) __attribute__((alias("t")));
extern "C" int a(int x) { return x; }
int main() { return a(1); }
