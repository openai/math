module

public import OAI.NumberTheory.Langlands.PNT.HeckeVP.Apply
public import OAI.NumberTheory.Langlands.PNT.HeckeBoundary.HeckeBoundary
public import OAI.NumberTheory.Langlands.GlobalTateAPI
import OAI.NumberTheory.Langlands.HeckeChar.EulerGrowth
import OAI.NumberTheory.Langlands.HeckeChar.GlobalNormPow
import OAI.NumberTheory.Langlands.HeckeChar.GlobalUnitary
import OAI.NumberTheory.Langlands.LFunctionContinuation

/-!
# The zero-free region and PNT for unitary Hecke characters

Apply the pole-pair machinery with the two possible poles aligned by the
character parameter. For the positive combination argument with the
square, the possible pole of the square invokes Landau positivity.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.PNT.HeckeVP

open Langlands

open EulerEst Langlands.HeckeChar
open scoped Classical
variable [GlobalTate] {K : Type} [Field K] [NumberField K] {χ : HeckeChar K}

private lemma pole (z : ℂ) :
    χ.euler.completed.ord z < 0 ↔ χ.IsNormPow ∧ (z = 1 - χ.param ∨ z = -χ.param) := by
  rw [GlobalTate.ord_negative]
  constructor
  · rintro (rfl|rfl)
    · exact ⟨⟨_,rfl⟩, Or.inr (by simp)⟩
    · exact ⟨⟨_,rfl⟩, Or.inl (by simp)⟩
  · rintro ⟨h,rfl|rfl⟩
    · right; simpa using χ.isNormPow_iff.mp h
    · left; simpa using χ.isNormPow_iff.mp h

private lemma pole_ord (z : ℂ) (h : z = 1 - χ.param ∨ z = -χ.param) :
    max (-χ.euler.completed.ord z) 0 = (if χ.IsNormPow then (1:ℕ) else 0) := by
  have := GlobalTate.ord_bound χ z
  split
  · have := (pole z).mpr ⟨by assumption, h⟩; omega
  · rename_i hn
    have : ¬ χ.euler.completed.ord z < 0 := fun a => hn ((pole z).mp a).1
    omega

private lemma pair (hu : χ.IsUnitary) :
    Pair χ.euler (if χ.IsNormPow then 1 else 0) (1-χ.param) (-χ.param) where
  tempered := χ.tempered hu
  continuation := GlobalTate.continuation χ
  fe := ⟨_, GlobalTate.hasFE hu⟩
  order := GlobalTate.quotOrderOne χ
  p_re := by simp [re_param, χ.isUnitary_iff.mp hu]
  q_re := by simp [re_param, χ.isUnitary_iff.mp hu]
  poles := fun z hz => ((pole z).mp hz).2
  at_p := pole_ord _ (Or.inl rfl)
  at_q := pole_ord _ (Or.inr rfl)

private lemma zeta : Pair (1 : HeckeChar K).euler 1 1 0 := by
  simpa using pair (χ := (1 : HeckeChar K)) (by intro; simp)

private lemma exceptional (h : (χ^2).IsNormPow) :
    χ.euler.completed.ord (1-χ.param) ≤ 0 := by
  let η := χ * normPow K (-χ.param)
  have ep : η.param = 0 := by simp [η]
  have sqr : η^2 = 1 := by
    rw [show η = _ from rfl, mul_pow, (χ^2).isNormPow_iff.mp h, param_pow,
      sq, ← normPow_add, ← normPow_add]
    convert normPow_zero K using 2
    push_cast
    ring
  have hp := pair (η.isUnitary_of_param_eq_zero ep)
  rw [ep, neg_zero, sub_zero] at hp
  have hq := quadratic zeta hp sqr
  rw [show η = _ from rfl, euler_mul_normPow,
    (GlobalTate.continuation χ).ord_completed_translate] at hq
  rwa [sub_eq_add_neg]

variable [Hadamard]

theorem region (hu : χ.IsUnitary) : HasRegion χ.euler := by
  have hu' : (χ^2).IsUnitary := by intro x; simp [sq, hu x]
  refine VP.region zeta (pair hu) (pair hu') (positive hu) ?_ ?_
  · simp
  · exact fun h => exceptional (by_contra fun hn => h (ite_eq_right hn))

theorem nonpos (hu : χ.IsUnitary) {s : ℂ} (hs : 1 ≤ s.re) :
    χ.euler.completed.ord s ≤ 0 := by
  obtain ⟨_,hc,h⟩ := region hu
  by_contra! hz
  exact (sub_lt_self _ (div_pos hc (Real.log_pos (by linarith [abs_nonneg s.im])))).not_ge
    (hs.trans (h s hz))

theorem admissible (hu : χ.IsUnitary) (h : χ.IsNormPow → χ = 1) :
    Admissible χ.euler (if χ = 1 then 1 else 0) where
  tempered := (pair hu).tempered
  continuation := (pair hu).continuation
  fe := (pair hu).fe
  order := (pair hu).order
  poles z hz := by
    obtain ⟨hn,e⟩ := (pole z).mp hz
    rw [h hn, param_one, sub_zero, neg_zero] at e
    exact e.symm
  at_one := by
    have := nonpos hu (s := 1) le_rfl
    split
    · subst χ; have := (zeta (K := K)).at_p; omega
    · rename_i hn
      have : ¬ χ.euler.completed.ord 1 < 0 := fun a => hn (h ((pole _).mp a).1)
      omega

theorem law [EulerPNT] : HeckePNT :=
  apply fun _ _ _ _ hu ht => ⟨admissible hu ht, region hu⟩

theorem boundary : HeckeBoundary where
  completed hu _ hs := nonpos hu hs
  uncompleted hu _ hs := by
    rw [← (pair hu).tempered.ord_completed (zero_lt_one.trans_le hs)]
    exact nonpos hu hs


omit [GlobalTate] [Hadamard] in
private theorem trivial_fin (h : IsOfFinOrder χ) (hn : χ.IsNormPow) : χ = 1 := by
  simpa [param_eq_zero_of_isOfFinOrder h] using χ.isNormPow_iff.mp hn

theorem admissible_fin (h : IsOfFinOrder χ) :
    Admissible χ.euler (if χ = 1 then 1 else 0) :=
  admissible (χ.isUnitary_of_isOfFinOrder h) (trivial_fin h)

omit [GlobalTate] [Hadamard] in
theorem finite_law [HeckePNT] (h : IsOfFinOrder χ) :
    HasPNT (ideals K) χ.atPrime (if χ = 1 then 1 else 0) :=
  HeckePNT.character χ (χ.isUnitary_of_isOfFinOrder h) (trivial_fin h)

end OAI.NumberTheory.Langlands.PNT.HeckeVP
