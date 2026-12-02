extern "C" int t(int x);
extern "C" int a(int) __attribute__((alias("t")));
int main() { return a(1); }
