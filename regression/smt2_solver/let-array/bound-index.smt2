(set-logic QF_ABV)

; ?i is an 8-bit index in x and a 16-bit index in y
(declare-fun a () (Array (_ BitVec 8) (_ BitVec 8)))
(declare-fun b () (Array (_ BitVec 16) (_ BitVec 8)))
(declare-fun j () (_ BitVec 8))
(declare-fun k () (_ BitVec 16))
(define-fun x () (Array (_ BitVec 8) (_ BitVec 8))
  (store a #x00 (let ((?i j)) (select a ?i))))
(define-fun y () (Array (_ BitVec 16) (_ BitVec 8))
  (store b #x0000 (let ((?i k)) (select b ?i))))
(assert (not (= (select x #x01) (select a #x01))))

(check-sat)
