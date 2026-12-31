module

public import OAI.NumberTheory.Langlands.LatticeModifications.Windlass.Rate
public import OAI.NumberTheory.Langlands.LatticeModifications.Windlass.Reel
public import Mathlib.Data.Matrix.Block

/-!
# Direct sums; moving a valid read into a summand
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Windlass

open _root_.Matrix

variable {n : ℕ} {E : Type}

section Plus

variable {I J : Type} {v : Weights n E I} {w : Weights n E J}

def join (v : Weights n E I) (w : Weights n E J) : Weights n E (I ⊕ J) :=
  Sum.elim v w

lemma Balanced.join (hv : Balanced v) (hw : Balanced w) : Balanced (join v w) := by
  intro e f σ
  obtain ⟨τ, ht⟩ := hv e f σ
  obtain ⟨ρ, hr⟩ := hw e f σ
  refine ⟨Equiv.sumCongr τ ρ, ?_⟩
  rintro (i|j) k
  · exact ht i k
  · exact hr j k

variable [DecidableEq E] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {O : Type} [CommRing O] (L : Reel v O) (M : Reel w O)

def Reel.plus (L : Reel v O) (M : Reel w O) : Reel (join v w) O where
  rep f := {
    toFun x := fromBlocks (L.rep f x) 0 0 (M.rep f x)
    map_one' := by rw [map_one, map_one, fromBlocks_one]
    map_mul' x y := by simp [fromBlocks_multiply] }
  natural f g x := by
    change fromBlocks _ 0 0 _ = g.mapMatrix (fromBlocks _ 0 0 _)
    rw [L.natural, M.natural]
    simp [RingHom.mapMatrix_apply, fromBlocks_map]
  peg_law f e k u := by
    change fromBlocks _ 0 0 _ = _
    rw [L.peg_law, M.peg_law, fromBlocks_diagonal]
    congr 1
    funext i
    cases i <;> rfl

/-- Conditions used on a read axis by the stability and rate arguments. -/
structure Reel.Live (L : Reel v O) (s : Stroke n E) (i : I) : Prop where
  positive : 0 < s.torque v i
  holds (C : Cell) (f : O →+* C.A) : (L.beam C f).Holds s i

lemma Reel.plus_live {s : Stroke n E} {j : J} (h : M.Live s j) :
    (L.plus M).Live s (.inr j) where
  positive := h.positive
  holds C f := by
    intro x k hk
    cases k with
    | inl _ => exact dvd_zero _
    | inr i => exact h.holds C f x i (fun e => hk (congrArg Sum.inr e))

end Plus

section Sigma

variable {D : Type} {I : D → Type} {w : ∀ d, Weights n E (I d)}

def paste (w : ∀ d, Weights n E (I d)) : Weights n E (Sigma I)
  | ⟨d, i⟩ => w d i

lemma balanced_paste (h : ∀ d, Balanced (w d)) : Balanced (paste w) := by
  intro e f σ
  choose τ ht using fun d => h d e f σ
  exact ⟨Equiv.sigmaCongrRight τ, fun i => ht i.1 i.2⟩

variable [DecidableEq E] [Fintype D] [DecidableEq D]
  [∀ d, Fintype (I d)] [∀ d, DecidableEq (I d)]
  {O : Type} [CommRing O]

def stack (L : ∀ d, Reel (w d) O) : Reel (paste w) O where
  rep f := {
    toFun x := blockDiagonal' (fun d => (L d).rep f x)
    map_one' := by simp only [map_one]; exact blockDiagonal'_one
    map_mul' x y := by simp only [map_mul]; exact blockDiagonal'_mul .. }
  natural f g x := by
    dsimp
    rw [RingHom.mapMatrix_apply, blockDiagonal'_map _ _ (map_zero _)]
    simp only [Reel.natural, RingHom.mapMatrix_apply]
  peg_law f e k u := by
    dsimp
    simp only [Reel.peg_law]
    rw [blockDiagonal'_diagonal]
    rfl

lemma stack_live (L : ∀ d, Reel (w d) O) {s : Stroke n E}
    {d : D} {i : I d} (h : (L d).Live s i) :
    (stack L).Live s ⟨d,i⟩ where
  positive := h.positive
  holds C f := by
    intro x k hk
    rcases k with ⟨d', j⟩
    change _ ∣ blockDiagonal' (fun d => (L d).rep f _) ⟨d', j⟩ ⟨d, i⟩
    by_cases e : d' = d
    · subst d'
      rw [blockDiagonal'_apply_eq]
      exact h.holds C f x j (fun p => hk (congrArg (Sigma.mk d) p))
    · rw [blockDiagonal'_apply_ne _ _ _ e]
      exact dvd_zero _

end Sigma

/-- Unique largest expansion exponent implies stability of the axis. -/
lemma Beam.holds_of_max {I : Type} [Fintype I] [DecidableEq I]
    [DecidableEq E] {w : Weights n E I} {C : Cell}
    (B : Beam w C) (s : Stroke n E) {r : I}
    (h : ∀ i ≠ r, s.span w i < s.span w r) :
    B.Holds s r := by
  intro x i hi
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le
    (show 0 ≤ s.span w r - s.span w i - 1 by have := h i hi; omega)
  refine ⟨C.t ^ k * B.whole (Step.Edge.dst x) i r, ?_⟩
  apply C.inj
  rw [map_mul, map_mul, ← C.pow_one, ← C.pow_nat,
    ← B.across s x i r, ← mul_assoc (C.pow k), ← mul_assoc,
    ← C.pow_add, ← C.pow_add]
  rw [show 1 + (k + (s.span w i - s.span w r)) = 0 by omega,
    C.pow_zero, one_mul]

end OAI.NumberTheory.Langlands.LatticeModifications.Windlass
