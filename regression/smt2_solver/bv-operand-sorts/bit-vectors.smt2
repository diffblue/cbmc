(set-logic QF_BV)

; concat and extract of bit-vectors, including the result of a signed
; operation and the bits of a float
(declare-fun x () (_ BitVec 8))
(declare-fun y () (_ BitVec 8))
(define-fun c () (_ BitVec 16) (concat x (bvsdiv y #x02)))
(assert (= ((_ extract 15 8) c) #x12))
(assert (= ((_ extract 7 0) c) #xfd))
(assert (= ((_ to_fp 8 24) (concat #x3f8 ((_ extract 19 0) #x000000))) ((_ to_fp 8 24) #x3f800000)))

(check-sat)
