; c is b with element 0 of (select b 1) set to 1.0, hence unsat. The outer
; index of the update is the constant ((_ sign_extend 32) (_ bv1 32)), not a
; literal, as cbmc --no-simplify --cprover-smt2 emits it for an update of a
; two-dimensional array of floats with a variable-length inner dimension.
(declare-fun b () (Array (_ BitVec 64) (Array (_ BitVec 64) (_ FloatingPoint 8 24))))
(define-fun one () (_ FloatingPoint 8 24) (fp #b0 #x7f #b00000000000000000000000))
(define-fun c () (Array (_ BitVec 64) (Array (_ BitVec 64) (_ FloatingPoint 8 24)))
  (store b ((_ sign_extend 32) (_ bv1 32))
    (store (select b ((_ sign_extend 32) (_ bv1 32))) (_ bv0 64) one)))
(assert (not (fp.eq (select (select c (_ bv1 64)) (_ bv0 64)) one)))
(check-sat)
