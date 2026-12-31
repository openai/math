module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Choquet representation

On a metrizable compact set in a space with separating dual, represent each
point by a probability measure carried by the extreme points.

The measure is chosen to maximize the integral of a strictly convex continuous
function `g` (a weighted sum of squares of separating functionals). The optimum,
among measures representing `x` on a certain subspace of continuous functions
satisfying affine identities, is `G x` where `G` is the pointwise infimum of
majorants of `g` from that space. Use Riesz extension to attain it. An optimal
measure gives full mass to the locus `g = G`. By strict convexity those points
are extreme.
-/

open MeasureTheory Set ContinuousMap
open scoped NNReal

noncomputable section
namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

section Envelope
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
    (p : Submodule ℝ C(X, ℝ))

/-- Positive extension with prescribed inequality. To extend a functional
(evaluation on `p`) so that it is nonnegative on `g`, we just need its positivity on all
majorants of `g` (plus positivity on positive functions). -/
private theorem dual (pc : ∀ c, const X c ∈ p) (x : X) (g : C(X, ℝ))
    (h : ∀ f ∈ p, g ≤ f → 0 ≤ f x) :
    ∃ L : C(X, ℝ) →ₗ[ℝ] ℝ, (∀ f ∈ p, L f = f x) ∧ (∀ f, 0 ≤ f → 0 ≤ L f) ∧ 0 ≤ L g := by
  let S : PointedCone ℝ C(X, ℝ) := {
    carrier := {f | ∃ a : ℝ, 0 ≤ a ∧ a • g ≤ f}
    zero_mem' := ⟨0, le_rfl, by simp⟩
    add_mem' := by
      rintro _ _ ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩
      exact ⟨_, add_nonneg ha hb, (add_smul ..).trans_le (fun y => add_le_add (ha' y) (hb' y))⟩
    smul_mem' := by
      rintro ⟨a, ha⟩ f ⟨b, hb, hb'⟩
      exact ⟨_, mul_nonneg ha hb, (mul_smul ..).trans_le fun y =>
        mul_le_mul_of_nonneg_left (hb' y) ha⟩
  }
  have pos (f : C(X, ℝ)) (hf : 0 ≤ f) : f ∈ S := ⟨0, le_rfl, by simpa⟩
  refine (riesz_extension S ((evalCLM ℝ x (M := ℝ)).toLinearMap.toPMap p) ?_ ?_).elim
    (fun L hL => ⟨L, fun f hf => hL.1 ⟨f, hf⟩, fun f hf => hL.2 f (pos f hf),
      hL.2 g ⟨1, by norm_num⟩⟩)
  · rintro ⟨f, hf⟩ ⟨a, ha, le⟩
    change a • g ≤ f at le
    change 0 ≤ f x
    rcases ha.eq_or_lt with rfl | ha
    · simpa using le x
    have := h _ (p.smul_mem a⁻¹ hf) fun y => (le_inv_mul_iff₀ ha).mpr (le y)
    exact nonneg_of_mul_nonneg_right this (by positivity)
  · exact fun f => ⟨⟨_, pc ‖f‖⟩, pos _ fun y => neg_le_iff_add_nonneg.mp
      ((neg_le_abs (f y)).trans (f.norm_coe_le_norm y))⟩

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

open scoped CompactlySupported in
/-- The representing measure can be carried by the coincidence locus between
a function and its upper envelope. -/
private theorem envelope (pc : ∀ c, const X c ∈ p) (x : X) (g : C(X, ℝ)) :
    ∃ μ : Measure X, IsFiniteMeasure μ ∧
      (∀ f ∈ p, ∫ y, f y ∂μ = f x) ∧
      ∀ᵐ y ∂μ, ∀ z, (∀ f ∈ p, g ≤ f → z ≤ f y) → z ≤ g y := by
  let I := {f : C(X, ℝ) // f ∈ p ∧ g ≤ f}
  let G y := ⨅ f : I, f.val y
  let top : I := ⟨_, pc ‖g‖, fun y => (le_abs_self _).trans (g.norm_coe_le_norm y)⟩
  have : Nonempty I := ⟨top⟩
  have ge : ⇑g ≤ G := fun y => le_ciInf fun f => f.2.2 y
  have bd (y) : BddBelow (range fun f : I => f.val y) :=
    ⟨g y, forall_mem_range.mpr fun f => f.2.2 y⟩
  have le (f : I) : G ≤ f.val := fun y => ciInf_le (bd y) f

  obtain ⟨L, e, pos, hi⟩ := dual p pc x (g - const X (G x)) fun f hf h => by
    have := le ⟨_, p.add_mem hf (pc (G x)), fun y => sub_le_iff_le_add.mp (h y)⟩ x
    exact nonneg_of_le_add_left this
  rw [map_sub, e _ (pc _), sub_nonneg] at hi
  let forget : C_c(X, ℝ) →ₗ[ℝ] C(X, ℝ) :=
    { toFun := fun f => f.toContinuousMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let P := PositiveLinearMap.mk₀ (L.comp forget) (fun f hf => pos _ hf)
  let μ := RealRMK.rieszMeasure P
  have rep (f : C(X, ℝ)) : ∫ y, f y ∂μ = L f :=
    RealRMK.integral_rieszMeasure P (CompactlySupportedContinuousMap.continuousMapEquiv f)
  have mean (f) (hf : f ∈ p) : ∫ y, f y ∂μ = f x := (rep f).trans (e f hf)
  refine ⟨μ, inferInstance, mean, ?_⟩

  have int (f : C(X, ℝ)) : Integrable f μ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have usc : UpperSemicontinuous G := upperSemicontinuous_ciInf bd
    (fun f => f.val.continuous.upperSemicontinuous)
  have iG : Integrable G μ := Integrable.of_mem_Icc (-‖g‖) ‖g‖ usc.measurable.aemeasurable
    (.of_forall fun y => ⟨(abs_le.mp (g.norm_coe_le_norm y)).1.trans (ge y), le top y⟩)
  have avg : ∫ y, G y ∂μ ≤ G x := le_ciInf fun f =>
    (integral_mono iG (int _) (le f)).trans_eq (mean f.val f.2.1)
  have full : ∫ y, G y ∂μ = ∫ y, g y ∂μ :=
    (avg.trans (hi.trans_eq (rep g).symm)).antisymm (integral_mono (int _) iG ge)
  have contact : G - ⇑g =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (sub_nonneg.mpr ge) (iG.sub (int _))).mp
      ((integral_sub iG (int _)).trans (sub_eq_zero.mpr full))
  exact contact.mono fun y hy z hz =>
    (show z ≤ G y from le_ciInf fun f => hz f.val f.2.1 f.2.2).trans_eq (sub_eq_zero.mp hy)

end Envelope

private lemma scale_series {ι E : Type} [Countable ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (F : ι → E) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ Summable fun i => w i • F i := by
  obtain ⟨d, pd, _, sd, -⟩ := NNReal.exists_pos_sum_of_countable one_ne_zero ι
  let w i := (d i : ℝ) / (‖F i‖ + 1)
  have pos i : 0 < w i := div_pos (pd i) (by positivity)
  refine ⟨w, pos, (NNReal.hasSum_coe.mpr sd).summable.of_norm_bounded fun i => ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (pos i).le]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (pos i).le).trans_eq (div_mul_cancel₀ _ (by positivity))

variable {E : Type} [AddCommGroup E] [TopologicalSpace E] [Module ℝ E]
    [SeparatingDual ℝ E] (S : Set E) [CompactSpace S] [SecondCountableTopology S]

private lemma exists_strict :
    ∃ g : C(S, ℝ), ∀ x y z : S, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 → x.val ≠ y.val →
      a • x.val + b • y.val = z.val → g z < a * g x + b * g y := by
  let U (f : E →L[ℝ] ℝ) := {p : S × S | f p.1 ≠ f p.2}
  obtain ⟨D, ct, cover⟩ := TopologicalSpace.isOpen_iUnion_countable U
    (fun f => isOpen_ne_fun (by fun_prop) (by fun_prop))

  let F (i : D) : C(S, ℝ) := ⟨fun x => i.val x ^ 2, by fun_prop⟩
  have := ct.to_subtype
  obtain ⟨w, pos, sum⟩ := scale_series F
  let g := ∑' i, w i • F i
  have series x : HasSum (fun i : D => w i * i.val x.val ^ 2) (g x) :=
    sum.hasSum.mapL (evalCLM ℝ x)

  refine ⟨g, fun x y z a b ha hb hab ne eq => ?_⟩
  have sep : (x, y) ∈ ⋃ f ∈ D, U f := by
    rw [cover]
    exact mem_iUnion.mpr (SeparatingDual.exists_separating_of_ne ne)
  obtain ⟨f, hf, ne⟩ := mem_iUnion₂.mp sep
  have gap (i : D) :
      a * (w i * i.val x ^ 2) + b * (w i * i.val y ^ 2) - w i * i.val z ^ 2 =
      w i * a * b * (i.val x - i.val y) ^ 2 := by
    rw [← eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      show b = 1 - a from by linarith]
    ring
  refine hasSum_lt (i := (⟨f, hf⟩ : D)) (fun i => sub_nonneg.mp ((gap i).ge.trans' ?_))
    (sub_pos.mp ((gap _).trans_gt ?_)) (series z)
    (((series x).mul_left a).add ((series y).mul_left b))
  · exact mul_nonneg (mul_nonneg (mul_nonneg (pos _).le ha.le) hb.le) (sq_nonneg _)
  · exact mul_pos (mul_pos (mul_pos (pos _) ha) hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))

/-- Choquet representation theorem in moment form. -/
public theorem choquet [MeasurableSpace S] [BorelSpace S] (t : S) :
    ∃ μ : Measure S, IsProbabilityMeasure μ ∧
      (∀ f : E →L[ℝ] ℝ, (∫ x, f x.val ∂μ) = f t.val) ∧
      ∀ᵐ x ∂μ, x.val ∈ S.extremePoints ℝ := by
  obtain ⟨g, strict⟩ := exists_strict S
  let p : Submodule ℝ C(S, ℝ) := {
    carrier := {f | ∀ x y z : S, ∀ a b : ℝ, a + b = 1 →
      a • x.val + b • y.val = z.val → f z = a * f x + b * f y}
    zero_mem' := by simp
    add_mem' := fun hf hk x y z a b h eq => by
      simp only [ContinuousMap.add_apply, hf x y z a b h eq, hk x y z a b h eq]; ring
    smul_mem' := fun _ _ hf x y z a b h eq => by
      simp only [ContinuousMap.smul_apply, smul_eq_mul, hf x y z a b h eq]; ring
  }
  have pc (c) : const S c ∈ p := fun _ _ _ _ _ h _ => by simp [← add_mul, h]
  have : T2Space E := SeparatingDual.t2Space (R := ℝ)
  obtain ⟨μ, fin, mean, ae⟩ := envelope p pc t g
  refine ⟨μ, ⟨?_⟩, fun f => ?_, ae.mono fun z hz =>
    mem_extremePoints_iff_left.mpr ⟨z.property, ?_⟩⟩
  · simpa [Measure.real_def, ENNReal.toReal_eq_one_iff] using mean _ (pc 1)
  · exact mean ⟨fun x => f x, by fun_prop⟩ fun x y z a b _ eq => by simp [← eq]
  · rintro x hx y hy ⟨a, b, ha, hb, hab, eq⟩
    by_cases h : x = y
    · simpa [← h, ← add_smul, hab] using eq
    exfalso
    refine (strict ⟨x, hx⟩ ⟨y, hy⟩ z a b ha hb hab h eq).not_ge
      (hz _ fun f hf le => ?_)
    rw [hf ⟨x, hx⟩ ⟨y, hy⟩ z a b hab eq]
    exact add_le_add (mul_le_mul_of_nonneg_left (le _) ha.le)
      (mul_le_mul_of_nonneg_left (le _) hb.le)

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
