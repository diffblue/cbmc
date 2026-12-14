(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(assert (not (= (bvlshr x #x0000000080000000) #x0000000000000000)))
(check-sat)
