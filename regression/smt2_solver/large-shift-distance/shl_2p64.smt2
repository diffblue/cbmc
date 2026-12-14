(set-logic QF_BV)
(declare-const x (_ BitVec 128))
; a distance of 2^64, which does not fit into 64 bits
(assert (not (= (bvshl x #x00000000000000010000000000000000) #x00000000000000000000000000000000)))
(check-sat)
