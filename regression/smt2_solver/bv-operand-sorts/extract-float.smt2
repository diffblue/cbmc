(set-logic QF_FPBV)

; extract is defined on bit-vectors only, not on FloatingPoint terms
(declare-fun x () (_ FloatingPoint 8 24))
(assert (= ((_ extract 7 0) x) #x00))

(check-sat)
