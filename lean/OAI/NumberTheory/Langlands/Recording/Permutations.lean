module

public import OAI.NumberTheory.Langlands.Recording.Wire
public import OAI.NumberTheory.Langlands.RaWidth

/-!
# Separating permutations: outputs

Auxiliary lemmas feeding into calibration (P2) and readings (P4).
Specific-size variants of SP §7.1;
not attempting every auxiliary statement (e.g. Gaussian charges).
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace Recording

open Probability.Langlands

open Equiv
open scoped BigOperators

def edgeCharge {I S : Type*} [Fintype I] (p : S → Perm I) (m : I → I → ℝ) (s : S) : ℝ :=
  (∑ i, m i (p s i)) / √(Fintype.card I)

def dotCharge {I S : Type*} [Fintype I] (p : S → Perm I) {n : ℕ}
    (x y : I × Fin n → Bool) (s : S) : ℝ :=
  (∑ i, ∑ k, bipolar (x (i,k)) * bipolar (y (p s i,k))) /
    √(Fintype.card I * (n : ℝ))

/-- Small-score normalization, i.i.d. sign vectors (P2). -/
def DotPerm (C : Ac) [Abel C] [Measured C] [LengthComplete C]
    (I : Type*) [Fintype I] [DecidableEq I] (S : Type*) [Fintype S] (b : ℕ) (H : ℝ) : Prop :=
  ∃ (E : C) (_ : 0 < len C E) (F : Score (Sb (copies S E))) (p : S → Perm I),
    F.FiniteStep ∧ F.InRange (-1) 1 ∧
    (∀ s, Function.Involutive (p s)) ∧
    EventLoss F p (1 / √(Fintype.card I)) ∧ bitCost F p ≤ H / √b ∧
    ∀ n : ℕ, 1000*b ≤ n →
      1 / H ≤ 𝔼 y, 𝔼 x : I × Fin n → Bool, F.width (dotCharge p x y)

/-- P4 readings normalization, deterministic edge signs. -/
def ReadPerm (C : Ac) [Abel C] [Measured C] [LengthComplete C]
    (I : Type*) [Fintype I] (S : Type*) [Fintype S] (b : ℕ) (H : ℝ) : Prop :=
  ∃ (E : C) (_ : 0 < len C E) (F : Score (Sb (copies S E))) (p : S → Perm I)
    (m : I → I → ℝ),
    F.FiniteStep ∧ F.InRange (-√(Fintype.card I)) √(Fintype.card I) ∧
    (∀ s, Function.Involutive (p s)) ∧
    EventLoss F p 1 ∧ bitCost F p ≤ H * √(Fintype.card I) / √b ∧
    (∀ i j, |m i j| = 1) ∧ (𝔼 s, (edgeCharge p m s)^2) ≤ H^2 ∧
    √(Fintype.card I) / H ≤ F.width (edgeCharge p m)

def half (b : ℕ) : ℕ := 2^(8*b)
abbrev Places (b : ℕ) := Fin (half b) ⊕ Fin (half b)
abbrev Sectors (b : ℕ) := Fin (b * half b) → Bool

end OAI.NumberTheory.Langlands.Recording
