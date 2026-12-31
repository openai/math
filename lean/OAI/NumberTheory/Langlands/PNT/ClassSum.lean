module

public import OAI.NumberTheory.Langlands.PNT.OverTheta
public import OAI.NumberTheory.Langlands.PNT.Class

/-!
Class-sum bound (primes) as in P7 `budget:class-sum`.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.PNT
open Real Finset Module

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

/-- Unramified with a Frobenius in C. -/
def inClass (C : Finset Gal(K/ℚ)) (p : Nat.Primes) : Prop :=
  (FinPlace.ratEquiv.symm p).Unram K ∧ ∃ w : FinPlace K, w.p = p ∧ w.arFrob ℚ ∈ C

lemma inClass_iff {C : Finset Gal(K/ℚ)}
    (hC : ∀ g ∈ C, ∀ g', IsConj g g' → g' ∈ C)
    {p : Nat.Primes} {w : FinPlace K} (hw : w.p = p)
    (hu : (FinPlace.ratEquiv.symm p).Unram K) :
    inClass C p ↔ w.arFrob ℚ ∈ C := by
  refine ⟨?_, fun h => ⟨hu, w, hw, h⟩⟩
  rintro ⟨-, w', hw', h⟩
  exact hC _ h _ (FinPlace.isConj_arFrob (by rw [FinPlace.restrict_rat,
    FinPlace.restrict_rat, hw', hw]))

open Classical in
lemma samples_inClass {C : Finset Gal(K/ℚ)} (hC : ∀ g ∈ C, ∀ g', IsConj g g' → g' ∈ C) :
    Samples ∅ (fun g => if g ∈ C then (1 : ℝ) else 0)
      (fun v => if inClass C v.p then 1 else 0) where
  eq v _ hu _ w hw := by
    have he : FinPlace.ratEquiv.symm v.p = v := FinPlace.ratEquiv.symm_apply_apply v
    simp only [inClass_iff hC (p := v.p) (w := w) (by rw [← hw, FinPlace.p_restrict])
      (by rwa [he])]
  range v := by
    by_cases hv : inClass C v.p
    · obtain ⟨w, -, hw⟩ := hv.2
      exact Or.inr ⟨w.arFrob ℚ, by simp [hv, hw]⟩
    exact Or.inl (ite_eq_right hv)

open Classical in
theorem ChebotarevLaw.inClass {r : Rate} (h : ChebotarevLaw r)
    {C : Finset Gal(K/ℚ)} (hC : ∀ g ∈ C, ∀ g', IsConj g g' → g' ∈ C) :
    HasPrimeLaw r primes (fun p => if inClass C p then (1 : ℝ) else 0)
      (C.card / (finrank ℚ K : ℝ)) := by
  apply HasPrimeLaw.of_rat
  simpa [div_eq_inv_mul, ← sum_filter] using h.samples (samples_inClass hC)

variable [SharpChebotarev]

lemma Samples.theta_rat {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Finset Nat.Primes} {φ : Gal(K/ℚ) → E} {w : Nat.Primes → E}
    (hw : Samples s φ (fun v => w v.p)) (X : ℝ) (hX : 1 ≤ X) :
    ‖primes.theta w X - X • (finrank ℚ K : ℝ)⁻¹ • ∑ g, φ g‖ ≤
      chebError K s X * ∑ g, ‖φ g‖ := by
  rw [← (grouping_rat _).theta]
  obtain ⟨wt, hm, he⟩ := hw.models
  refine theta_estimate_sum (fun g => ?_) φ he
  unfold chebError
  simpa using chebBound.theta (hm g) X hX

open Classical in
/-- Sum over primes for one (or any union of) conjugacy classes. Error
proportional to cardinality. The main term density uses the same finset. -/
theorem class_sum {C : Finset Gal(K/ℚ)}
    (hC : ∀ g ∈ C, ∀ g', IsConj g g' → g' ∈ C) (X : ℝ) (hX : 1 ≤ X) :
    |(∑ p ∈ primes.through X with inClass C p, log (p : ℕ)) -
      X * (C.card / (finrank ℚ K : ℝ))| ≤
      chebC * (√X * (1 + log X) * (logRD K + (1 + log X))) * C.card := by
  have he := Samples.theta_rat (w := fun p => if inClass C p then (1 : ℝ) else 0)
    (samples_inClass hC) X hX
  simpa [Size.theta, div_eq_inv_mul, chebError, apply_ite abs, ← sum_filter] using he

end OAI.NumberTheory.Langlands.PNT
