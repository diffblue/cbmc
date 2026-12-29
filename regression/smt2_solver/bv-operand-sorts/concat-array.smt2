(set-logic QF_ABV)

; concat is defined on bit-vectors only, not on arrays
(declare-fun a () (Array (_ BitVec 8) (_ BitVec 8)))
(assert (= (concat a #x00) #x0000))

(check-sat)
