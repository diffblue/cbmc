; In (_ FloatingPoint 2 8), i.e., e = 2, f = 7, the exponent difference
; that add and fma align their operands by is narrower than the clamped
; distance of limit_distance, which then has to return it unchanged.
; -1.875 + 2.0 = 1.0 * -1.875 + 2.0 = 0.125, a subnormal.
(set-logic QF_FP)
(declare-const s (_ FloatingPoint 2 8))
(declare-const r (_ FloatingPoint 2 8))
(assert (= s (fp.add RNE (fp #b1 #b01 #b1110000) (fp #b0 #b10 #b0000000))))
(assert (= r (fp.fma RNE (fp #b0 #b01 #b0000000) (fp #b1 #b01 #b1110000) (fp #b0 #b10 #b0000000))))
(assert (or (not (fp.eq s (fp #b0 #b00 #b0010000))) (not (fp.eq r (fp #b0 #b00 #b0010000)))))
(check-sat)
