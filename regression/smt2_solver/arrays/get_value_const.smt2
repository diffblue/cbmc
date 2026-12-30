; c is a constant array that no index expression reads, and d updates it at a
; symbolic index.
(set-logic QF_ABV)
(declare-fun i () (_ BitVec 8))
(define-fun c () (Array (_ BitVec 8) (_ BitVec 8))
  ((as const (Array (_ BitVec 8) (_ BitVec 8))) #x07))
(define-fun d () (Array (_ BitVec 8) (_ BitVec 8)) (store c i #x05))
(assert (= i #x02))
(assert (= (select d #x02) #x05))
(check-sat)
(get-value (c))
(get-value (d))
