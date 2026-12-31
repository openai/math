module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Badge

/-! Putting badges side by side. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion
open Matrix
open scoped Ac Space

section
variable {d e : Type} [Fintype d] [Fintype e]

abbrev blk {R : Type} [Zero R] (A : Matrix d d R) (B : Matrix e e R) :=
  fromBlocks A 0 0 B

lemma dot_blk {R : Type} [Semiring R] (A : Matrix d d R) (B : Matrix e e R)
    (p q : d ⊕ e → R) :
    p ⬝ᵥ blk A B *ᵥ q =
      (p ∘ Sum.inl) ⬝ᵥ A *ᵥ (q ∘ Sum.inl) + (p ∘ Sum.inr) ⬝ᵥ B *ᵥ (q ∘ Sum.inr) := by
  simp [blk, mulVec, dotProduct, Fintype.sum_sum_type]

variable [Phases] [PhaseLaws] (A : Matrix d d ℤ) (B : Matrix e e ℤ)

lemma parity_blk (l) :
    parity (blk A B) l = parity A (l ∘ Sum.inl) * parity B (l ∘ Sum.inr) := by
  simp only [parity, deg, dot_blk, zpow_add₀ (delta_ne _), zpow_add₀ (phase_ne _ _),
    Function.comp_def]
  ring

lemma deck_blk (l p) :
    deck (blk A B) 0 l p =
      deck A 0 (l ∘ Sum.inl) (p ∘ Sum.inl) * deck B 0 (l ∘ Sum.inr) (p ∘ Sum.inr) := by
  unfold deck
  rw [parity_blk]
  simp [pairing, mulVec, dotProduct, Fintype.sum_sum_type, blk]
  ring

end

namespace Badge

variable [Phases] {L : Type} [AddCommGroup L] [PhaseLaws]
variable (a b : Badge L)

@[instance_reducible] def tensor : Badge L where
  d := a.d ⊕ b.d
  B := blk a.B b.B
  symm := by
    simp [Matrix.IsSymm, blk, fromBlocks_transpose, a.symm.eq, b.symm.eq]
  v := {
    toFun x := Sum.elim (a.v x) (b.v x)
    map_zero' := by funext i; cases i <;> simp
    map_add' := by intro x y; funext i; cases i <;> simp
  }
  c p := a.c (p ∘ Sum.inl) * b.c (p ∘ Sum.inr)
  ne p := mul_ne_zero (a.ne _) (b.ne _)
  cocycle p l hl := by
    change a.c (_ + l ∘ Sum.inl) * b.c (_ + l ∘ Sum.inr) = _
    rw [a.cocycle _ (l:=l ∘ Sum.inl) (fun i => hl _),
      b.cocycle _ (l:=l ∘ Sum.inr) (fun i => hl _), deck_blk]
    exact mul_mul_mul_comm ..

lemma tensor_q (x) : (a.tensor b).q x = a.q x + b.q x := dot_blk ..

lemma tensor_tw (x) (p : a.d ⊕ b.d → P) :
    (a.tensor b).tw x p = a.tw x (p ∘ Sum.inl) + b.tw x (p ∘ Sum.inr) := by
  have he : mp (blk a.B b.B) = blk (mp a.B) (mp b.B) := by
    ext i j : 1; cases i <;> cases j <;> simp [blk]
  simp only [tw, twist, add_zero]
  change vp (Sum.elim (a.v x) (b.v x)) ⬝ᵥ mp (blk a.B b.B) *ᵥ p = _
  rw [he, dot_blk]
  rfl

lemma tensor_c (p : a.d ⊕ b.d → P) :
    (a.tensor b).c p = a.c (p ∘ Sum.inl) * b.c (p ∘ Sum.inr) := rfl

end Badge

namespace Tile

variable [Phases] {L : Type} [AddCommGroup L] [PhaseLaws]
variable {C : Ac} [Space C] [Tensor C] {X Y : C}

/-- Put two tiles side by side. The joint grid needn't be uniquely determined. -/
def Pair (a : Tile L X) (b : Tile L Y) (c : Tile L (X ⊗ₒ Y)) :=
  ∃ g : Grid (a.badge.d ⊕ b.badge.d → DeckMod) (X ⊗ₒ Y),
    Joint a.grid b.grid g ∧ c = ⟨a.badge.tensor b.badge, g⟩

variable {a : Tile L X} {b : Tile L Y} {c : Tile L (X ⊗ₒ Y)}

lemma Pair.q (h : a.Pair b c) (x) : c.q x = a.q x + b.q x := by
  obtain ⟨_, _, rfl⟩ := h
  exact a.badge.tensor_q b.badge x

lemma exists_pair [Abel C] [Measured C] [SpaceTensor C] {W : Bank C}
    (h : W.Deep) (ha : W.good a) (hb : W.good b) :
    ∃ c, a.Pair b c ∧ W.good c := by
  obtain ⟨g, hg, ok⟩ := h.joint ha hb
  exact ⟨_, ⟨g, hg, rfl⟩, ok⟩

end Tile

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
