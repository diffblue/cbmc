
/* FUNCTION: __asm_fnstcw */

extern int __CPROVER_rounding_mode;
unsigned short __VERIFIER_nondet_unsigned_short(void);

void __asm_fnstcw(void *dest)
{
  // The rounding mode is bits 10 and 11 in the control word. The other bits
  // (exception masks, precision control) are not modeled.
  unsigned int other = __VERIFIER_nondet_unsigned_short() & ~0x0c00u;
  unsigned int rounding = (unsigned int)__CPROVER_rounding_mode << 10;
  *(unsigned short *)dest = (unsigned short)(other | rounding);
}

/* FUNCTION: __asm_fstcw */

extern int __CPROVER_rounding_mode;
unsigned short __VERIFIER_nondet_unsigned_short(void);

void __asm_fstcw(void *dest)
{
  // The rounding mode is bits 10 and 11 in the control word. The other bits
  // (exception masks, precision control) are not modeled.
  unsigned int other = __VERIFIER_nondet_unsigned_short() & ~0x0c00u;
  unsigned int rounding = (unsigned int)__CPROVER_rounding_mode << 10;
  *(unsigned short *)dest = (unsigned short)(other | rounding);
}

/* FUNCTION: __asm_fldcw */

extern int __CPROVER_rounding_mode;

void __asm_fldcw(void *src)
{
  // the rounding mode is bits 10 and 11 in the control word
  __CPROVER_rounding_mode = ((*(const unsigned short *)src) >> 10) & 3;
}

/* FUNCTION: __asm_stmxcsr */

extern int __CPROVER_rounding_mode;
unsigned int __VERIFIER_nondet_unsigned_int(void);

void __asm_stmxcsr(void *dest)
{
  // The rounding mode is bits 13 and 14 in the SSE control and status
  // register. The other bits (exception flags and masks, flush-to-zero,
  // denormals-are-zero) are not modeled.
  *(unsigned int *)dest = (__VERIFIER_nondet_unsigned_int() & ~0x6000u) |
                          ((unsigned int)__CPROVER_rounding_mode << 13);
}

/* FUNCTION: __asm_ldmxcsr */

extern int __CPROVER_rounding_mode;

void __asm_ldmxcsr(void *src)
{
  // the rounding mode is bits 13 and 14 in the SSE control and status
  // register
  __CPROVER_rounding_mode = ((*(const unsigned int *)src) >> 13) & 3;
}

/* FUNCTION: __asm_mfence */

void __asm_mfence(void)
{
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
}

/* FUNCTION: __asm_sfence */

void __asm_sfence(void)
{
  // orders stores before later stores only; stores may still be delayed
  // beyond later loads
  __CPROVER_fence("WWfence");
}

/* FUNCTION: __asm_lfence */

void __asm_lfence(void)
{
  // orders loads before later loads and stores only; stores may still be
  // delayed beyond later loads
  __CPROVER_fence("RRfence", "RWfence");
}
