module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel.PrimeMoment
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Recovery at a prime

Measures invariant along the kernel of Q on a time slice are determined by
their moments. Hence amplitudes visible at price one separate group elements,
and relative states can be recovered at all positive prices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel

open MeasureTheory.Langlands

open Set Filter Topology _root_.MeasureTheory

attribute [local irreducible] score

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {K : Kernel D G} {E : Experiments D}

open scoped Analysis.Langlands.Frobenius
variable {Q : D →ₜ* G} {d : UDual G → ℝ} {p q t : ℝ}

variable (G) in
/-- Measure uniqueness, supplied by Peter-Weyl. -/
class MeasurePW : Prop where
  ext : ∀ [MeasurableSpace G] [BorelSpace G] {μ ν : Measure G} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν],
    (∀ X : UDual G, ∫ x, X.ρ x ∂μ = ∫ x, X.ρ x ∂ν) → μ = ν

/-- Right invariance restricted to a slice. -/
def Saturated (Q : D →ₜ* G) (t : ℝ) (μ : Measure D) : Prop :=
  ∀ v, time v = 0 → Q v = 1 →
    (μ.restrict (slice t)).map (·*v) = μ.restrict (slice t)

variable [T2Space G]

omit [CompactSpace G] [IsTopologicalGroup G] in
private lemma lift_integral [MeasurableSpace G] [BorelSpace G]
    (onto : ∀ x, ∃ a, time a = t ∧ Q a = x) (f : BoundedContinuousFunction D ℝ) :
    ∃ g : C(G, ℝ), ∀ μ : Measure D, μ (slice t) < ⊤ → Saturated Q t μ →
      ∫ a in slice t, f a ∂μ = ∫ x, g x ∂((μ.restrict (slice t)).map Q) := by
  let N := kerTime D ⊓ Q.ker
  have : CompactSpace N := isCompact_iff_compactSpace.mp
    ((isCompact_slice 0).inter_right (isClosed_eq Q.continuous continuous_const))
  have : CompactSpace (slice (D := D) t) :=
    isCompact_iff_compactSpace.mp (isCompact_slice t)
  let u a := ∫ v : N, f (a * (v : D)) ∂haarProb N
  have cf : Continuous (Function.uncurry fun (a : D) (v : N) => f (a * (v : D))) := by
    unfold Function.uncurry
    fun_prop
  have cu : Continuous u := by
    simpa using continuous_parametric_integral_of_continuous (μ := haarProb N) cf isCompact_univ
  choose a ha ea using onto
  have eq b (hb : b ∈ slice t) : u (a (Q b)) = u b := by
    change time b = t at hb
    have hv : b⁻¹ * a (Q b) ∈ N := by
      change time _ = 0 ∧ Q _ = 1
      simp [time_mul,ha,hb,ea]
    simpa [u, mul_assoc] using integral_mul_left_eq_self (μ := haarProb N)
      (fun v : N => f (b * (v : D))) ⟨_, hv⟩
  have cg : Continuous (fun x => u (a x)) := by
    have c : Continuous (fun b : slice t => Q b.val) := by fun_prop
    apply (c.isClosedMap.isQuotientMap c (fun x => ⟨⟨a x, ha x⟩, ea x⟩)).continuous_iff.mpr
    exact (cu.comp continuous_subtype_val).congr (fun b => (eq b b.property).symm)
  refine ⟨⟨_, cg⟩, fun μ fin sat => ?_⟩
  have : IsFiniteMeasure (μ.restrict (slice t)) := ⟨by simpa⟩
  have inv (v : N) : ∫ b in slice t, f (b * (v : D)) ∂μ = ∫ b in slice t, f b ∂μ := by
    rw [← integral_map (by fun_prop) f.continuous.aestronglyMeasurable,
      sat v v.property.1 v.property.2]
  symm
  calc
    _ = ∫ b in slice t, u b ∂μ := by
      refine (integral_map Q.continuous.measurable.aemeasurable cg.aestronglyMeasurable).trans ?_
      exact integral_congr_ae ((ae_restrict_mem (isCompact_slice t).measurableSet).mono (fun b hb => eq b hb))
    _ = _ := by
      unfold u
      rw [integral_integral_swap (Integrable.of_bound cf.aestronglyMeasurable ‖f‖
        (Eventually.of_forall fun _ => f.norm_coe_le_norm _))]
      simp [inv]

omit [CompactSpace G] [IsTopologicalGroup G] in
lemma moment_ext [MeasurePW G] (onto : ∀ x, ∃ a, time a = t ∧ Q a = x)
    {μ ν : Measure D} (fm : μ (slice t) < ⊤) (fn : ν (slice t) < ⊤)
    (sm : Saturated Q t μ) (sn : Saturated Q t ν)
    (h : ∀ X : UDual G, moment Q X t μ = moment Q X t ν) :
    μ.restrict (slice t) = ν.restrict (slice t) := by
  borelize G
  have : IsFiniteMeasure (μ.restrict (slice t)) := ⟨by simpa⟩
  have : IsFiniteMeasure (ν.restrict (slice t)) := ⟨by simpa⟩
  have e : (μ.restrict (slice t)).map Q = (ν.restrict (slice t)).map Q := by
    apply MeasurePW.ext
    intro X
    exact (integral_map Q.continuous.measurable.aemeasurable
      (continuous_ρ X).aestronglyMeasurable).trans ((h X).trans
      (integral_map Q.continuous.measurable.aemeasurable
      (continuous_ρ X).aestronglyMeasurable).symm)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  obtain ⟨g, hg⟩ := lift_integral onto f
  rw [hg μ fm sm, hg ν fn sn, e]

namespace Prime

variable [AtPrime D] (H : K.Prime E Q d)
include H

omit [T2Space G] in
lemma saturated (hp : 0 < p) (hq : 0 < q) (x y : G) (t) :
    Saturated Q t (K.S p q x y) :=
  fun v hv ev => H.ker_right hp hq x y v hv ev t

variable [RowPW G] [MeasurePW G]

lemma detect_g (g : G) (h : ∀ X : UDual G, K.amp Q X 1 1 ≠ 0 → X.ρ g = 1) :
    g = 1 := by
  apply H.faithful
  intro x p q hp hq y
  have hc : Set.Countable (times D : Set ℝ) := by
    change (range (time : D → ℝ)).Countable
    rw [(finiteHyp D).range_time]
    exact countable_range (fun n : ℤ => n • period D)
  have : Countable (times D) := hc.to_subtype
  have univ : (⋃ t : times D, slice (D := D) t.val) = Set.univ :=
    eq_univ_of_forall (fun a => mem_iUnion.mpr ⟨tick a, rfl⟩)
  rw [← Measure.restrict_univ (μ := K.S p q (g * x) y),
    ← Measure.restrict_univ (μ := K.S p q x y),
    ← univ, Measure.restrict_iUnion_congr]
  rintro ⟨t, ht⟩
  refine moment_ext (H.addr ht) (H.slice_fin hp hq _ _ t) (H.slice_fin hp hq _ _ t)
    (H.saturated hp hq _ _ _) (H.saturated hp hq _ _ _) (fun X => ?_)
  rw [H.reveal X hp hq _ _ ht, H.reveal X hp hq _ _ ht]
  by_cases z : K.amp Q X p (Real.exp t * q) = 0
  · simp [z]
  have := h X ((H.amp_ne X hp (mul_pos (Real.exp_pos _) hq)).mp z)
  simp [map_mul, ρ_inv, this]
lemma see {x y : G} (h : ∀ X : UDual G, K.amp Q X 1 1 ≠ 0 → X.ρ x = X.ρ y) :
    x = y := by
  apply inv_mul_eq_one.mp
  exact H.detect_g _ fun X z => by
    rw [map_mul, ← h X z, ← map_mul, inv_mul_cancel, map_one]

lemma read_rel (hp : 0 < p) (hq : 0 < q) (x y x' y' : G) :
    K.S p q x y = K.S p q x' y' ↔ x⁻¹ * y = x'⁻¹ * y' := by
  constructor
  · intro e
    apply H.see
    intro X v
    exact smul_right_injective _ ((H.amp_ne X hp hq).mpr v)
      ((H.show_zero X hp hq x y).symm.trans (by rw [e, H.show_zero X hp hq]))
  · intro e
    rw [← H.gauge hp hq x⁻¹ x y, ← H.gauge hp hq x'⁻¹ x' y',
      e, inv_mul_cancel, inv_mul_cancel]

lemma recovery_all (P : Set ℝ) (hP : P ⊆ Ioi 0) : K.Recovery P := by
  intro I z x y hz _ e
  cases isEmpty_or_nonempty I with
  | inl _ => exact ⟨1, isEmptyElim⟩
  | inr h =>
    obtain ⟨i⟩ := h
    refine ⟨y i * (x i)⁻¹, fun j p q _ _ _ => congrArg (K.S p q · _) ?_⟩
    by_cases ne : i = j
    · simp [ne]
    rw [mul_assoc, ((H.read_rel (hP (hz i)) (hP (hz j)) ..).mp (e i j ne)),
      mul_inv_cancel_left]

end Prime

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel
