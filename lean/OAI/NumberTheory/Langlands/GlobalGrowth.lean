module

public import OAI.NumberTheory.Langlands.HeckeChar.GlobalContinuation
import OAI.NumberTheory.Langlands.OrderGrowth
import OAI.NumberTheory.Langlands.LFunctionContinuation
import OAI.NumberTheory.Langlands.HeckeChar.EulerGrowth

/-!
# Growth of Hecke L-functions
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeChar.TateData

open MerUnits Real

private def Bound (S : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ a : ℝ, 1 < a → ∃ C > 0, ∀ z ∈ S, ‖f z‖ ≤ exp (C * (1 + ‖z‖) ^ a)

variable {S T : Set ℂ} {f g : ℂ → ℂ}

private theorem of_bounded (hf : ∃ C, ∀ z ∈ S, ‖f z‖ ≤ C) : Bound S f := by
  intro a ha
  obtain ⟨C,h⟩ := hf
  refine ⟨max C 1, by positivity, fun z hz ↦ (h z hz).trans ?_⟩
  have le_exp (x : ℝ) : x ≤ exp x := by linarith [add_one_le_exp x]
  exact (le_max_left _ 1).trans ((le_mul_of_one_le_right (by positivity)
    (one_le_rpow (by simp) (by linarith))).trans (le_exp _))

private theorem of_const (z : ℂ) : Bound S (fun _ ↦ z) :=
  of_bounded ⟨_, fun _ _ ↦ le_rfl⟩

private theorem of_entire {f : MerUnits} (hf : f.EntireOrderOne) : Bound S f := by
  intro a ha
  obtain ⟨C,hC,h⟩ := hf.growth a ha
  exact ⟨_,hC,fun z _ ↦ h z⟩

private theorem of_id : Bound S (fun z ↦ z) := of_entire entireOrderOne_X

private theorem Bound.mul (hf : Bound S f) (hg : Bound S g) :
    Bound S (fun z ↦ f z * g z) := by
  intro a ha
  obtain ⟨C,hC,h⟩ := hf a ha
  obtain ⟨D,hD,j⟩ := hg a ha
  refine ⟨C+D, by positivity, fun z hz ↦ ?_⟩
  rw [add_mul, exp_add, norm_mul]
  exact mul_le_mul (h z hz) (j z hz) (norm_nonneg _) (exp_pos _).le

private theorem Bound.add (hf : Bound S f) (hg : Bound S g) :
    Bound S (fun z ↦ f z + g z) := by
  intro a ha
  obtain ⟨C,hC,h⟩ := hf a ha
  obtain ⟨D,hD,j⟩ := hg a ha
  refine ⟨1 + max C D, by positivity, fun z hz ↦ (norm_add_le ..).trans ?_⟩
  rw [add_mul, exp_add, one_mul]
  have h1 : 2 ≤ exp ((1 + ‖z‖) ^ a) := by
    have h0 : 1 ≤ (1 + ‖z‖) ^ a := one_le_rpow (by simp) (by linarith)
    linarith [add_one_le_exp ((1 + ‖z‖) ^ a)]
  apply le_trans _ (mul_le_mul_of_nonneg_right h1 (by positivity))
  rw [two_mul]
  refine add_le_add ((h z hz).trans ?_) ((j z hz).trans ?_) <;> gcongr <;> simp

private theorem Bound.sub (hf : Bound S f) (hg : Bound S g) :
    Bound S (fun z ↦ f z - g z) := by
  simpa [sub_eq_add_neg] using hf.add ((of_const (-1)).mul hg)

private theorem Bound.union (hf : Bound S f) (ht : Bound T f) : Bound (S ∪ T) f := by
  intro a ha
  obtain ⟨C,hC,h⟩ := hf a ha
  obtain ⟨D,hD,j⟩ := ht a ha
  refine ⟨max C D, by positivity, ?_⟩
  rintro z (hz|hz)
  · exact (h z hz).trans (by gcongr; exact le_max_left ..)
  · exact (j z hz).trans (by gcongr; exact le_max_right ..)

private theorem mul_entire {f g : MerUnits} (hf : Bound S f) (ho : ∀ z ∈ S, 0 ≤ f.ord z)
    (hg : g.EntireOrderOne) : Bound S (f * g : MerUnits) := by
  intro a ha
  obtain ⟨C,hC,h⟩ := hf.mul (of_entire hg) a ha
  refine ⟨C,hC,fun z hz ↦ ?_⟩
  rw [mul_apply (ho z hz) (hg.ord_nonneg z)]
  exact h z hz

variable {F : Type} [Field F] [NumberField F]
variable (d : TateData F) (χ : HeckeChar F)

private abbrev dualArch := χ⁻¹.euler.archFactor⁻¹.reflect 1

private def aux := χ.euler.archFactor⁻¹ * dualArch χ

private theorem entire_dual : (dualArch χ).EntireOrderOne :=
  χ⁻¹.euler.entireOrderOne_inv_archFactor.reflect _

private theorem entire_aux : (aux χ).EntireOrderOne :=
  χ.euler.entireOrderOne_inv_archFactor.mul (entire_dual χ)

/-- Both archimedean factors canceled on their respective half planes. -/
private def modified := (χ.denom * χ.LStar) * aux χ

include d

private theorem ord_modified (s : ℂ) : 0 ≤ (modified χ).ord s := by
  rw [modified, ord_mul]
  exact add_nonneg (d.ord_nonneg χ s) ((entire_aux χ).ord_nonneg s)

private theorem middle (a b : ℝ) :
    Bound {s | a ≤ s.re ∧ s.re ≤ b} (modified χ) := by
  let S := {s : ℂ | a ≤ s.re ∧ s.re ≤ b}
  refine mul_entire ?_ (fun s _ ↦ d.ord_nonneg χ s) (entire_aux χ)
  rw [funext (d.denom_LStar χ)]
  obtain ⟨C,hC⟩ := (d.pair χ).good_f.bound_tail χ b
  obtain ⟨D,hD⟩ := (d.pair χ).good_g.bound_tail χ⁻¹ (1-a)
  have h₁ : Bound S (χ.tail d.μ (d.f χ)) := of_bounded ⟨_,fun _ hs ↦ hC _ hs.2⟩
  have h₂ : Bound S (fun s ↦ χ⁻¹.tail d.μ (d.g χ) (1-s)) :=
    of_bounded ⟨_,fun s hs ↦ hD _ (by rw [Complex.sub_re, Complex.one_re]; gcongr; exact hs.1)⟩
  exact (((of_entire χ.entireOrderOne_denom).mul (h₁.add h₂)).sub
    ((of_const _).mul ((of_id.add (of_const _)).sub (of_const _)))).add
      ((of_const _).mul (of_id.add (of_const _)))

private theorem right {b : ℝ} (hb : -χ.exponent + 1 < b) :
    Bound {s | b ≤ s.re} (modified χ) := by
  have he : modified χ = χ.euler.L * (χ.denom * dualArch χ) := by
    rw [modified, LStar, aux]
    conv_rhs =>
      rw [← one_mul (χ.euler.L * _), ← mul_inv_cancel χ.euler.archFactor]
    ac_rfl
  rw [he]
  obtain ⟨C,hC⟩ := (d.continuation χ).exists_bound_L χ.hasGrowth hb
  exact mul_entire (of_bounded ⟨C,fun s hs ↦ (hC s hs).1⟩)
    (fun s hs ↦ ((d.continuation χ).ord_L χ.hasGrowth (hb.trans_le hs)).ge)
    (χ.entireOrderOne_denom.mul (entire_dual χ))

private theorem left {a : ℝ} (ha : -χ⁻¹.exponent + 1 < 1-a) :
    Bound {s | s.re ≤ a} (modified χ) := by
  have he : modified χ = (χ⁻¹.euler.L.reflect 1) *
      (χ.denom * χ.epsilon * χ.euler.archFactor⁻¹) := by
    rw [modified, d.LStar_FE χ, LStar, map_mul, aux, dualArch, map_inv]
    conv_rhs =>
      rw [← one_mul ((χ⁻¹.euler.L.reflect 1) * _),
        ← mul_inv_cancel (χ⁻¹.euler.archFactor.reflect 1)]
    ac_rfl
  have ha' {s : ℂ} (hs : s.re ≤ a) : 1 - a ≤ (1-s).re := by
    rw [Complex.sub_re, Complex.one_re]; linarith
  have hε : χ.epsilon.EntireOrderOne := by
    obtain ⟨c,hc⟩ := d.eps χ
    rw [hc]
    exact (entireOrderOne_const c).mul (entireOrderOne_expLinear _)
  rw [he]
  obtain ⟨C,hC⟩ := (d.continuation χ⁻¹).exists_bound_L χ⁻¹.hasGrowth ha
  refine mul_entire (of_bounded ⟨C,fun s hs ↦ ?_⟩) (fun s hs ↦ ?_)
    ((χ.entireOrderOne_denom.mul hε).mul χ.euler.entireOrderOne_inv_archFactor)
  · rw [reflect_apply]; exact (hC _ (ha' hs)).1
  · rw [ord_reflect]
    exact ((d.continuation χ⁻¹).ord_L χ⁻¹.hasGrowth (ha.trans_le (ha' hs))).ge

private theorem entire_modified : (modified χ).EntireOrderOne := by
  obtain ⟨a,ha⟩ := exists_lt χ⁻¹.exponent
  obtain ⟨b,hb⟩ := exists_gt (-χ.exponent + 1)
  have hl := d.left χ (a := a) (by linarith)
  refine ⟨d.ord_modified χ, fun r hr ↦ ?_⟩
  obtain ⟨C,hC,h⟩ := hl.union ((d.right χ hb).union (d.middle χ a b)) r hr
  refine ⟨C,hC,fun z ↦ h z ?_⟩
  rcases le_total z.re a with ha|ha
  · exact .inl ha
  rcases le_total b z.re with hb|hb
  · exact .inr (.inl hb)
  · exact .inr (.inr ⟨ha,hb⟩)

theorem quotOrderOne : χ.euler.completed.QuotOrderOne := by
  have h : χ.LStar.QuotOrderOne := by
    simpa [modified] using
      ((d.entire_modified χ).quotOrderOne.div (entire_aux χ).quotOrderOne).div
        χ.entireOrderOne_denom.quotOrderOne
  rw [completed_eq]
  exact χ.euler.entireOrderOne_conductorFactor.quotOrderOne.mul h

end OAI.NumberTheory.Langlands.HeckeChar.TateData

namespace OAI.NumberTheory.Langlands

open HeckeChar _root_.MeasureTheory
open scoped NNReal

theorem HeckeChar.exists_tateData {F : Type} [Field F] [NumberField F]
    [LocalTate] [LocalChar.StandardTheory] [GlobalInputs F]
    {μ ν : Measure (Idele F)} {c : ℝ≥0} (hμ : IsTensorMeasure μ) (hc : 0 < c)
    (h : UnfoldLaw μ ν c) : Nonempty (TateData F) := by
  choose f g p using fun χ ↦ exists_canonicalPair χ hμ
  exact ⟨μ, ν, c, hc, h, f, g, p, GlobalProof.epsilon_hasExponent, GlobalProof.epsilon_eq⟩

theorem globalTate_of_data (h : ∀ F : Type, ∀ [Field F] [NumberField F], Nonempty (TateData F)) :
    GlobalTate where
  continuation {F} _ _ χ := (h F).some.continuation χ
  quotOrderOne {F} _ _ χ := (h F).some.quotOrderOne χ
  ord_negative {F} _ _ χ := (h F).some.ord_negative χ
  ord_bound {F} _ _ χ := (h F).some.ord_bound χ
  ord_L_negative {F} _ _ χ := (h F).some.ord_L_negative χ
  ord_L_bound {F} _ _ χ := (h F).some.ord_L_bound χ
  LStar_FE {F} _ _ χ := (h F).some.LStar_FE χ
  completed_FE {F} _ _ χ := (h F).some.completed_FE χ
  hasFE {F} _ _ {χ} := (h F).some.hasFE χ

end OAI.NumberTheory.Langlands
