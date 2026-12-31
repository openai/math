module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WireSys

/-!
# Arithmetic models of a wire system

Given an abstract wire system S, a model M means an arithmetic with a constant
system on these wires and an interpretation of predicates of S as generic
cuts. The interpretation preserves PP operations, tensoring and rank.

No spanning assumption; no neutrality assumption.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open ArithmeticIntersections

variable {C : Ac.{0}} [Tensor C]

/-- Arithmetic model of a wire system. -/
structure ArithModel (S : WireSys C) where
  R : Arith
  F : TFun C R.B
  emb : S.Emb (R.wireOver F)

namespace ArithModel

variable {S : WireSys C} (M : S.ArithModel) {X : C}

/-- The bundle interpreting a wire. -/
abbrev bundle (X : C) : M.R.Bundle := M.F.bundle X

/-- The generic cut interpreting a wire predicate. -/
def cut (p : S.pred X) : (M.bundle X).Cut := M.emb p

/-- Degree on wire predicates. -/
def d (p : S.pred X) : EReal := (M.bundle X).d (M.cut p)

/-- The interpretation uses all generic cuts on wires. -/
def Full : Prop := ∀ ⦃X⦄, Function.Surjective (M.cut (X := X))

theorem cut_injective : Function.Injective (M.cut (X := X)) :=
  M.emb.injective

@[simp] theorem cut_inj {p q : S.pred X} : M.cut p = M.cut q ↔ p = q :=
  M.cut_injective.eq_iff

open Classical in
/-- Decoding. Returns bottom for cuts outside the model. -/
def ofCut (p : (M.bundle X).Cut) : S.pred X :=
  if h : ∃ q, M.cut q = p then h.choose else ⊥

@[simp] theorem ofCut_cut (p : S.pred X) : M.ofCut (M.cut p) = p := by
  have h : ∃ q, M.cut q = M.cut p := ⟨_, rfl⟩
  rw [ofCut, dite_eq_left h]
  exact M.cut_injective h.choose_spec

theorem Full.cut_ofCut {M : S.ArithModel} (h : M.Full) (p : (M.bundle X).Cut) :
    M.cut (M.ofCut p) = p := by
  obtain ⟨p, rfl⟩ := h p
  rw [ofCut_cut]

end ArithModel
end OAI.NumberTheory.Langlands.WireSys
