module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.ScaleDichotomy
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.InitialApproximation
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.ElementaryBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.ScaleArithmetic

/-!
# Proof of the dichotomy

This builds on the proof of the return bounds.
Standard diagonal argument as in LocalEstimates.SamplingBound.Cut,
adapted here.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights

open MvPolynomial Filter Real

variable {σ F : Type} [NormedField F] {s : Stage} {a : σ → F}
  {κ : ℝ} {P : ℕ → MvPolynomial σ ℤ}

private lemma breaches (h : Haze s a P) (hκ : 0 < κ) :
    ∀ᶠ n in atTop, Violation a κ (s.k n) (P n) := by
  filter_upwards [h.little _ hκ, h.faint.lt (sub_lt_self 1 hκ)] with n hn hn'
  exact ⟨h.nz _, sizeBound_iff.mpr ((le_abs_self _).trans hn), hn'.le⟩

private lemma resists (hκ : 0 < κ) (h : ∀ᶠ n in atTop, Separates a κ (s.k n))
    (hn : ∀ n, P n ≠ 0) (hp : s.Little (fun n => weight (P n))) :
    ∀ᶠ n in atTop, exp (-(s.k n ^ (1 - κ))) < ‖aeval a (P n)‖ := by
  filter_upwards [h, hp _ hκ] with n h₁ h₂
  exact h₁ _ (hn _) (sizeBound_iff.mpr ((le_abs_self _).trans h₂))

private lemma extracts (h : ¬ Crisp s a) :
    ∃ (f : ℕ → ℕ) (hf : StrictMono f), StrictMono (s.k ∘ f) ∧
      ∃ P, Haze (subStage s f hf) a P ∧ ∀ j : ℕ, Violation a (1 / (j + 1)) (s.k (f j)) (P j) := by
  unfold Crisp at h
  push Not at h
  let q (j : ℕ) : ℝ := 1 / (j + 1)
  have hq j : 0 < q j := by unfold q; positivity
  obtain ⟨g, hg, hg'⟩ := extraction_forall_of_frequently (fun j => h _ (hq j))
  obtain ⟨k, hk, hk'⟩ := strictMono_subseq_of_tendsto_atTop (s.grows.comp hg.tendsto_atTop)
  have hkg j : ∃ P, Violation a (q j) (s.k (g (k j))) P := by
    have b : ¬ Separates a (q j) (s.k (g (k j))) := by
      intro hb
      apply hg' (k j)
      refine hb.weaken (s.one_lt _).le (one_div_le_one_div_of_le (by positivity) ?_)
      exact_mod_cast Nat.succ_le_succ (hk.id_le j)
    unfold Separates at b
    push Not at b
    exact b
  choose P hP using hkg
  refine ⟨_, hg.comp hk, hk', P, ⟨fun j => (hP j).1, ?_, ?_⟩, hP⟩
  · exact little_iff.mpr ⟨q, fun j => (hq j).le, tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun j =>
        (Real.norm_of_nonneg (weight_nonneg _)).trans_le (sizeBound_iff.mp (hP j).2.1)⟩
  · exact faint_iff.mpr ⟨q, fun j => (hq j).le, tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun j => (hP j).2.2⟩

private lemma equiv : Crisp s a ↔ Avoids s a := by
  constructor
  · rintro ⟨κ, hκ, h⟩ f hf P hn hp
    exact ⟨κ, hκ, resists (s := subStage s f hf) hκ (hf.tendsto_atTop.eventually h) hn hp⟩
  · intro h
    by_contra hv
    obtain ⟨f, hf, -, P, hP, -⟩ := extracts hv
    obtain ⟨δ, hδ, h'⟩ := h f hf P hP.nz hP.little
    obtain ⟨j, h₁, h₂⟩ := (h'.and (breaches hP hδ)).exists
    exact h₁.not_ge h₂.2.2

private lemma has [CharZero F] (seed : InitialCoordinates) : DichotomyAt s a where
  iff_avoids := equiv
  extract := extracts
  converse h _ := breaches h
  uniform := by
    rintro ⟨κ, hκ, h⟩
    obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min hκ zero_lt_one)
    rw [lt_min_iff] at hδ'
    have h' : ∀ᶠ n in atTop, Separates a δ (s.k n) :=
      h.mono fun n hn => hn.weaken (s.one_lt n).le hδ'.1.le
    exact ⟨δ, ⟨hδ, hδ'.2⟩, h', fun _ => resists hδ h'⟩
  ai := by
    rintro ⟨κ, hκ, h⟩
    have hf : ∃ᶠ K in atTop, Separates a κ K := fun hf =>
      h.frequently (s.grows.eventually hf)
    refine @seed σ F _ _ κ hκ a hf (algebraicClosure ℚ F) ?_
    exact algebraicClosure.isAlgebraic ℚ F

public theorem Dichotomy.of_prerequisites (seed : InitialCoordinates) : Dichotomy where
  arch _ _ := has seed
  padic _ _ _ _ := has seed

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights
