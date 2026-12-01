// Like the Linux kernel's MODULE_INFO() in a header (include/linux/pwm.h has
// MODULE_IMPORT_NS("PWM")): a static object marked used whose name is the
// same in every translation unit that includes the header, and whose value
// depends on the including file.
#define STR2(x) #x
#define STR(x) STR2(x)
static const char modinfo[] __attribute__((used, section(".modinfo"))) =
  STR(MODNAME) ".import_ns=PWM";
