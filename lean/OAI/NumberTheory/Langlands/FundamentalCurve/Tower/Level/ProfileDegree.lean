module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Grade

/-! Degree of a compactly supported profile on compact orbits. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open _root_.MeasureTheory
open scoped CompactlySupported

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L : T.Level) [L.CompactLaws]

lemma grade_labels : Grade.Labels L.compactLaw CompactPt.label :=
  ⟨CompactPt.isLocallyConstant_label,L.ae_compactLaw⟩

/-- Degree on continuous compactly supported profiles. -/
def divDeg : C_c(L.CompactPt, ℝ) →ₗ[ℝ] ℝ :=
  L.grade_labels.degree

/-- Complex version. -/
def divDegC : C_c(L.CompactPt, ℂ) →ₗ[ℂ] ℂ :=
  L.grade_labels.degree

lemma divDeg_def (f) : L.divDeg f = ∑' v, ∫ x, f x ∂(L.compactLaw v) := rfl

lemma divDegC_def (f) : L.divDegC f = ∑' v, ∫ x, f x ∂(L.compactLaw v) := rfl

lemma divDeg_mono : Monotone L.divDeg := L.grade_labels.degree_mono

lemma divDeg_complex {f : C_c(L.CompactPt, ℝ)} {g : C_c(L.CompactPt, ℂ)} (e : ∀ x, g x = (f x : ℂ)) :
    L.divDegC g = L.divDeg f :=
  L.grade_labels.degree_complex e

lemma divDeg_sum (f : C_c(L.CompactPt, ℝ)) {s : Finset (Option Nat.Primes)}
    (hs : CompactPt.label '' tsupport f ⊆ s) :
    L.divDeg f = ∑ i ∈ s, ∫ x, f x ∂(L.compactLaw i) :=
  L.grade_labels.degree_sum f hs

open Classical in
/-- Profile one on a compact orbit. -/
def cycleUnit (v : Option Nat.Primes) : C_c(L.CompactPt, ℝ) where
  toFun x := if x.label = v then 1 else 0
  continuous_toFun := (CompactPt.isLocallyConstant_label.comp
    (fun w => if w = v then (1 : ℝ) else 0)).continuous
  hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact
    (CompactPt.isCompact_label v) (fun _ hx => by_contra fun h => hx (ite_eq_right h))

open Classical in
lemma cycleUnit_apply (v : Option Nat.Primes) (x) :
    L.cycleUnit v x = if x.label = v then 1 else 0 := rfl

lemma divDeg_unit (v : Option Nat.Primes) : L.divDeg (L.cycleUnit v) = 1 := by
  classical
  have e (w) : (∫ x, L.cycleUnit v x ∂(L.compactLaw w)) = if w = v then 1 else 0 := by
    refine (integral_congr_ae (g := fun _ => if w = v then 1 else 0)
      ((L.ae_compactLaw w).mono ?_)).trans ?_
    · intro x hx
      rw [cycleUnit_apply, hx]
    · simp
  simp [divDeg_def, e]

lemma divDeg_surjective : Function.Surjective L.divDeg :=
  fun r => ⟨r • L.cycleUnit none, by rw [map_smul, divDeg_unit, smul_eq_mul, mul_one]⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
