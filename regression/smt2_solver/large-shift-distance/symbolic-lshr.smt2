; the shift distance 2^64 shifts out all bits
(set-logic QF_BV)
(declare-const x (_ BitVec 128))
(declare-const n (_ BitVec 128))
(assert (= x #x00000000000000000000000000000005))
(assert (bvuge n #x00000000000000010000000000000000))
(assert (bvule n #x00000000000000010000000000000000))
(assert (not (= (bvlshr x n) #x00000000000000000000000000000000)))
(check-sat)
