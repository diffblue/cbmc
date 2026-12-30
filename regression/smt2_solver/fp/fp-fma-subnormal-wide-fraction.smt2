; The product of the smallest subnormal of (_ FloatingPoint 4 61), i.e.,
; f = 60, e = 4, with itself is 2^-132, which rounds to +0. fma adds at a
; fraction width of 2 * 61 + 5 = 127 bits, far more than 2^e, which must
; not make the exponent wrap during normalisation.
(set-logic QF_FP)
(declare-const a (_ FloatingPoint 4 61))
(declare-const r (_ FloatingPoint 4 61))
(assert (= a (fp #b0 #b0000 #b000000000000000000000000000000000000000000000000000000000001)))
(assert (= r (fp.fma RNE a a (fp #b0 #b0000 #b000000000000000000000000000000000000000000000000000000000000))))
(assert (not (and (fp.isZero r) (fp.isPositive r))))
(check-sat)
