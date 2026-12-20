module

public import OAI.NumberTheory.RankCircuits.Bose.Flat

/-! # Dyadic growth -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bose
open Chip OAI.NumberTheory.ExtendedRiemannHypothesis

/-- Fee function with dyadic increments w log 2, error falling as 1/t. -/
def Doubles (f : ℝ → ℝ) (w c : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → |f (2*t) - f t - w * Real.log 2| ≤ c / t

variable {f g : ℝ → ℝ} {w v c d : ℝ}

lemma Doubles.sub (hf : Doubles f w c) (hg : Doubles g v d) :
    Doubles (f - g) (w-v) (c+d) := by
  intro t ht
  dsimp
  rw [add_div]
  convert! (abs_sub _ _).trans (add_le_add (hf t ht) (hg t ht)) using 2
  ring

lemma Doubles.nonneg (hf : Doubles f w c) : 0 ≤ c := by
  simpa only [div_one] using (abs_nonneg _).trans (hf 1 zero_lt_one)

lemma Doubles.iter (hf : Doubles f w c) (n : ℕ) (t : ℝ) (ht : 0 < t) :
    |f (2^n*t) - f t - w * (n * Real.log 2)| ≤ 2*c / t := by
  induction n generalizing t with
  | zero => simpa using div_nonneg (mul_nonneg zero_le_two hf.nonneg) ht.le
  | succ n ih =>
    rw [pow_succ,mul_assoc,Nat.cast_succ]

    convert! (abs_add_le _ _).trans (add_le_add (ih (2*t) (by positivity)) (hf t ht)) using 1
    · congr 1; ring
    · field_simp; ring

open scoped Classical

def sites {X : Type} (r : Pair X) (F : Finset (Pair X)) :=
  (insert r F).image Pair.site

/-- Dyadic estimate input to high temperature analysis. -/
def Doubling (S K : Type) [Field K] : Prop :=
  ∀ {X : Type} (r : Pair X) (F : Finset (Pair X)), Good r F →
    ∃ c, ∀ {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} (p : Price W v) (σ : X → S),
      Doubles (fun t => thermal p σ t r F) (W ((sites r F).image σ)) c
