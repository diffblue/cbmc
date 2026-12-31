(set-logic QF_ABV)

; ?v is a 16-bit vector in x and an 8-bit vector in y
(declare-fun b () (_ BitVec 16))
(declare-fun c () (_ BitVec 8))
(define-fun x () (Array (_ BitVec 1) (_ BitVec 8))
  (let ((?v b))
    (store ((as const (Array (_ BitVec 1) (_ BitVec 8))) ((_ extract 7 0) ?v))
      #b1 ((_ extract 15 8) ?v))))
(define-fun y () (Array (_ BitVec 1) (_ BitVec 8))
  (let ((?v c)) ((as const (Array (_ BitVec 1) (_ BitVec 8))) ?v)))
(assert (= (select x #b1) #x01))
(assert (= (select x #b0) (select y #b1)))
(assert (not (= ((_ extract 7 0) b) c)))

(check-sat)
