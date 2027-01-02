; a is read at index 0 only, and b updates a at index 1. The array decision
; procedure does not convert the element of a at index 1, which no constraint
; mentions.
(set-logic QF_ABV)
(declare-fun a () (Array (_ BitVec 8) (_ BitVec 8)))
(define-fun b () (Array (_ BitVec 8) (_ BitVec 8)) (store a #x01 #x05))
(assert (= (select a #x00) #x03))
(assert (= (select b #x00) #x03))
(check-sat)
(get-value (a))
(get-value (b))
