module

public import OAI.NumberTheory.Langlands.LMS.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Dyadic tuple mixture of a family of Gaussian points
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS

open ProbabilityTheory

variable {C : Ac} [Tensor C] [Rows C] {S : LMS C} {A : Row C}

/-- Displacement from zero is centered Gaussian. -/
def IsGauss₀ (x : S A) : Prop :=
  displacement 0 x = gaussianReal 0 (dist x 0 ^ 2).toNNReal

variable {X : Type*} [Dist X]

/-- Lift a dyadic tuple by a Gaussian point extending `f`. Squared distances
scale by the time parameter `t`. The index is logarithmic. -/
def DyadicMix (t : ℝ) (f : X → S A) (k : ℕ) : Prop :=
  ∃ m : (Fin (2^k) → X) → S A, (∀ x, m (fun _ => x) = f x) ∧
    (∀ x y, dist (m x) (m y) ^ 2 = t * ((∑ i, dist (x i) (y i) ^ 2) / 2^k)) ∧
    ∀ x, IsGauss₀ (m x)

theorem DyadicMix.at_zero {t : ℝ} {f : X → S A} :
    DyadicMix t f 0 ↔
    (∀ x y, dist (f x) (f y) ^ 2 = t * dist x y ^ 2) ∧ ∀ x, IsGauss₀ (f x) := by
  constructor
  · rintro ⟨m, hd, hm, hg⟩
    refine ⟨fun x y => ?_, fun x => hd x ▸ hg _⟩
    rw [← hd, ← hd, hm]
    simp
  · rintro ⟨hf, hg⟩
    unfold DyadicMix
    rw [pow_zero]
    refine ⟨fun x => f (x 0), fun _ => rfl, fun x y => ?_, fun x => hg _⟩
    simp [hf]


/-- Double a dyadic mixture along a square-root formula for `f`.
`join` is typically tensor followed by action of an isomorphism. -/
theorem DyadicMix.double {t : ℝ} {k : ℕ} {B : Row C} {g : X → S B}
    (h : DyadicMix (t / 2) g k) (f : X → S A) (join : S B → S B → S A)
    (hf : ∀ x, join (g x) (g x) = f x)
    (hd : ∀ x y x' y', IsGauss₀ x → IsGauss₀ y → IsGauss₀ x' → IsGauss₀ y' →
      dist (join x y) (join x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2)
    (hg : ∀ x y, IsGauss₀ x → IsGauss₀ y → IsGauss₀ (join x y)) :
    DyadicMix t f (k+1) := by
  obtain ⟨m, hm, hd', hg'⟩ := h
  let I := Fin (2^k)
  let e : I ⊕ I ≃ Fin (2^(k+1)) :=
    finSumFinEquiv.trans <| finCongr (by rw [pow_succ, mul_two])
  refine ⟨fun x => join (m fun i => x (e (.inl i))) (m fun i => x (e (.inr i))), ?_, ?_, ?_⟩
  · intro x
    simp only [hm, hf]
  · intro x y
    rw [hd _ _ _ _ (hg' _) (hg' _) (hg' _) (hg' _), hd', hd',
      ← e.sum_comp (fun i => dist (x i) (y i) ^ 2), Fintype.sum_sum_type]
    ring
  · exact fun x => hg _ _ (hg' _) (hg' _)

end OAI.NumberTheory.Langlands.LMS
