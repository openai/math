module
public import OAI.Tactic.RelationalAlgebra.Step

/-!
# Lowering lemmas: column operation agrees with scalar instance

Given proofs that the children of an operation evaluate to their
scalar counterparts, conclude the same for the operation. We use
one such lemma per constructor, with the same parameters/header,
to match both layers syntactically and minimize work in definitional
equality during checking.
-/

public section
namespace OAI.Tactic.RelationalAlgebra.Bridge
open SIMD

theorem index (k) (i : BitVec k) : Col.index k i.toNat = i :=
  by simp [Col.index, BitVec.ofNat_toNat]

theorem lit (w c i) : Col.lit w c i = Op.lit w c := rfl

theorem row (w k n) (f : Col w) (i) (x : Col k) (a) (h : x i = a) :
    Col.lookup w k n f x i = Op.row w k n f a := by subst a; rfl

theorem rank (w k n) (f : Col w) (i) (x : Col w) (a) (h : x i = a) :
    Col.rankCol w k n f x i = Op.rank w k n f a := by subst a; rfl

theorem extract (w s k i) (x : Col w) (a) (h : x i = a) :
    Col.extract w s k x i = Op.extract w s k a := by subst a; rfl

theorem mux (w i) (x : Col 1) (y z : Col w) (a b c)
    (h : x i = a) (k : y i = b) (l : z i = c) :
    Col.mux w x y z i = Op.mux w a b c := by subst a b c; rfl

theorem not (w i) (x : Col w) (a) (h : x i = a) :
    Col.not w x i = Op.not w a := by subst a; rfl

theorem app (w k i) (x : Col w) (y : Col k) (a b) (h : x i = a) (g : y i = b) :
    Col.app w k x y i = Op.app w k a b := by subst a b; rfl

theorem and (w i) (x y : Col w) (a b) (h : x i = a) (g : y i = b) :
    Col.and w x y i = Op.and w a b := by subst a b; rfl

theorem or (w i) (x y : Col w) (a b) (h : x i = a) (g : y i = b) :
    Col.or w x y i = Op.or w a b := by subst a b; rfl

theorem xor (w i) (x y : Col w) (a b) (h : x i = a) (g : y i = b) :
    Col.xor w x y i = Op.xor w a b := by subst a b; rfl

theorem eq (w i) (x y : Col w) (a b) (h : x i = a) (g : y i = b) :
    Col.eq w x y i = Op.eq w a b := by subst a b; rfl

theorem ult (w i) (x y : Col w) (a b) (h : x i = a) (g : y i = b) :
    Col.ult w x y i = Op.ult w a b := by subst a b; rfl

theorem add (w i) (x y : Col w) (a b) (h : x i = a) (g : y i = b) :
    Col.add w x y i = Op.add w a b := by subst a b; rfl

theorem sub (w i) (x y : Col w) (a b) (h : x i = a) (g : y i = b) :
    Col.sub w x y i = Op.sub w a b := by subst a b; rfl

theorem mul (w i) (x y : Col w) (a b) (h : x i = a) (g : y i = b) :
    Col.mul w x y i = Op.mul w a b := by subst a b; rfl

theorem udiv (w i) (x y : Col w) (a b) (h : x i = a) (g : y i = b) :
    Col.udiv w x y i = Op.udiv w a b := by subst a b; rfl

theorem umod (w i) (x y : Col w) (a b) (h : x i = a) (g : y i = b) :
    Col.umod w x y i = Op.umod w a b := by subst a b; rfl

theorem shl (w k i) (x : Col w) (y : Col k) (a b) (h : x i = a) (g : y i = b) :
    Col.shl w k x y i = Op.shl w k a b := by subst a b; rfl

theorem lshr (w k i) (x : Col w) (y : Col k) (a b) (h : x i = a) (g : y i = b) :
    Col.lshr w k x y i = Op.lshr w k a b := by subst a b; rfl

-- Conclude when the row is in bounds.

theorem check (k n) (i : BitVec k) (f : Col 1) (a)
    (h : f i.toNat = a)
    (proof : Col.All n f)
    (hi : Op.ult k i (Op.lit k n) = Op.lit 1 1) :
    a = Op.lit 1 1 :=
  h.symm.trans (proof _ (Step.lt_of_below i hi))

theorem expand (w k n) (i : BitVec k) (f : Col w) (a)
    (h : f i.toNat = a)
    (hi : Op.ult k i (Op.lit k n) = Op.lit 1 1) :
    Op.row w k n f i = a := by
  rwa [Op.row, Col.get, ite_eq_left (Step.lt_of_below i hi)]

end OAI.Tactic.RelationalAlgebra.Bridge
