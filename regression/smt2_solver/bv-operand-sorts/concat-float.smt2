(set-logic QF_FPBV)

; concat is defined on bit-vectors only, not on FloatingPoint terms
(declare-fun x () (_ FloatingPoint 8 24))
(assert (= (concat x #x00) #x0000000000))

(check-sat)
