module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Shelf
public import OAI.ArithmeticGeometry.Langlands.RedBounds
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Bounded defect in discriminant margins

A single bound for all precisions. Via the away-from-p discriminant bound.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticGeometry.Langlands

open PNT _root_.NumberField Real Module

lemma pDiff_le_logRD (K : Type) [Field K] [NumberField K] (p : Nat.Primes) :
    logPrime p * pDiff K p ≤ logRD K := by
  unfold logPrime pDiff logRD
  rw [← mul_div_assoc, mul_comm (log _), ← log_pow]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hp := p.property.pos
  apply log_le_log (by positivity)
  have hd := (discr_ne_zero K)
  simpa using (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) (Nat.ordProj_dvd _ p))

lemma log_rootDiscr (K : Type) [Field K] [NumberField K] :
    log (rootDiscr K) = logRD K := by
  have hd := discr_ne_zero K
  rw [rootDiscr_def, logRD]
  rw [log_rpow (by positivity), Int.cast_abs]
  ring

lemma Margin.nonneg {F K : GField} {p : Nat.Primes} {d : ℝ}
    (h : Margin F K p d) : 0 ≤ d :=
  (abs_nonneg _).trans h.base

lemma margin_of_away (F K : GField) (p : Nat.Primes)
    {c : ℝ} (hc : logRD K ≤ logPrime p * pDiff K p + c) :
    Margin F K p (logRD F + c) := by
  have h₁ := pDiff_le_logRD F p
  have h₂ := pDiff_le_logRD K p
  have hf := logRD_nonneg F
  constructor
  · rw [log_rootDiscr, abs_of_nonneg hf]; linarith
  rw [log_rootDiscr, relDiff, mul_sub]
  have : 0 ≤ logPrime p * pDiff F p := mul_nonneg (logPrime_pos p).le (pDiff_nonneg ..)
  rw [abs_of_nonneg (by linarith)]
  linarith

variable [RedBounds] [PDiffLaws] {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : ZpMatRep p (AbsGal ℚ) ι)

lemma margin_levels (hc : M.barRep.IsContinuous) (hr : M.barRep.FinitelyRamified)
    (F : GField) :
    ∃ d : ℝ, ∀ m : ℕ, 0 < m → Margin F (F ⊔ M.level m) ⟨p,Fact.out⟩ d := by
  obtain ⟨c,h⟩ := M.logRD_away_sup_level hc hr F
  refine ⟨_, fun m hm => margin_of_away _ _ _ (c := c) ?_⟩
  obtain ⟨v,hv⟩ := FinPlace.p_surjective (K := (F ⊔ M.level m : GField)) ⟨p,Fact.out⟩
  have hz := h m hm v (by rw [hv])
  rwa [← pDiff_eq v, hv, mul_comm] at hz

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
