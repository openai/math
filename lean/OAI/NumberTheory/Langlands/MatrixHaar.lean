module

public import Mathlib.Algebra.MvPolynomial.Eval
public import OAI.NumberTheory.Langlands.MGL.LocalDefs
public import OAI.MeasureTheory.Langlands.MatMeasure
public import Mathlib.MeasureTheory.Measure.WithDensity

import OAI.NumberTheory.Langlands.LocalScale
import OAI.LieTheory.Langlands.OpenUnits

/-!
# Matrix-coordinate Haar on GL

The usual Haar measure in matrix coordinates: Lebesgue (or additive Haar)
times the inverse determinant norm to power n.
Also Haar-nullity of polynomial zero sets.
-/

@[expose] public section

noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

section

/-!
## Haar-nullity for polynomials

We use the elementary sufficient condition of continuity and polynomiality
on every line. The proof only uses radial lines from a known nonzero value,
finiteness of zeros, and Haar measure class invariance under invertible
homotheties.
-/

open Polynomial Filter

namespace OAI.NumberTheory.Langlands

variable {K : Type} [NontriviallyNormedField K]
  {E : Type*} [AddCommGroup E] [Module K E] [TopologicalSpace E]

structure LinePoly (f : E → K) : Prop where
  continuous : Continuous f
  line (x y : E) : ∃ p : K[X], ∀ t : K, f (x + t • y) = p.eval t

namespace LinePoly

variable {f g : E → K}

lemma const (a : K) : LinePoly (fun _ : E ↦ a) :=
  ⟨continuous_const, fun _ _ ↦ ⟨C a, fun _ ↦ by simp⟩⟩

lemma add (hf : LinePoly f) (hg : LinePoly g) : LinePoly (fun x ↦ f x + g x) := by
  refine ⟨hf.continuous.add hg.continuous, fun x y ↦ ?_⟩
  obtain ⟨p, hp⟩ := hf.line x y
  obtain ⟨q, hq⟩ := hg.line x y
  exact ⟨p + q, fun t ↦ by rw [eval_add, hp, hq]⟩

lemma mul (hf : LinePoly f) (hg : LinePoly g) : LinePoly (fun x ↦ f x * g x) := by
  refine ⟨hf.continuous.mul hg.continuous, fun x y ↦ ?_⟩
  obtain ⟨p, hp⟩ := hf.line x y
  obtain ⟨q, hq⟩ := hg.line x y
  exact ⟨p * q, fun t ↦ by rw [eval_mul, hp, hq]⟩

lemma neg (hf : LinePoly f) : LinePoly (fun x ↦ -f x) := by
  simpa using (const (-1)).mul hf

lemma sub (hf : LinePoly f) (hg : LinePoly g) : LinePoly (fun x ↦ f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

variable {ι κ : Type*}

lemma sum (s : Finset ι) {g : ι → E → K} (h : ∀ i, LinePoly (g i)) :
    LinePoly (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (0 : K) (E := E)
  | insert _ _ ha ih => simp_rw [Finset.sum_insert ha]; exact (h _).add ih

lemma prod (s : Finset ι) {g : ι → E → K} (h : ∀ i, LinePoly (g i)) :
    LinePoly (fun x ↦ ∏ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (1 : K) (E := E)
  | insert _ _ ha ih => simp_rw [Finset.prod_insert ha]; exact (h _).mul ih

lemma eval (p : MvPolynomial ι K) {g : E → ι → K}
    (h : ∀ i, LinePoly (fun x ↦ g x i)) :
    LinePoly (fun x ↦ MvPolynomial.eval (g x) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp_rw [MvPolynomial.eval_C]; exact const a
  | add p q ih ih' => simp_rw [map_add]; exact ih.add ih'
  | mul_X p i ih => simp_rw [map_mul, MvPolynomial.eval_X]; exact ih.mul (h i)

lemma det [DecidableEq ι] [Fintype ι] {A : E → Matrix ι ι K}
    (h : ∀ i j, LinePoly (fun x ↦ A x i j)) :
    LinePoly (fun x ↦ (A x).det) := by
  simp_rw [Matrix.det_apply']
  exact sum _ (fun _ ↦ (const _).mul (prod _ (fun _ ↦ h _ _)))

lemma linear (hc : Continuous f) (h : ∀ x y t, f (x + t • y) = f x + t * f y) :
    LinePoly f :=
  ⟨hc, fun x y ↦ ⟨C (f x) + X * C (f y), fun t ↦ by rw [h, eval_add, eval_mul, eval_X, eval_C, eval_C]⟩⟩

lemma coord (i : ι) : LinePoly (fun x : ι → K ↦ x i) :=
  linear (continuous_apply i) (fun _ _ _ ↦ rfl)

lemma entry (i : ι) (j : κ) : LinePoly (fun x : Matrix ι κ K ↦ x i j) :=
  linear (by fun_prop) (fun _ _ _ ↦ rfl)

variable [LocalFld K] [MeasurableSpace E] [BorelSpace E] [IsTopologicalAddGroup E]
  [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]
  [ContinuousSMul K E]

theorem ae_ne_zero (hf : LinePoly f) {x : E} (hx : f x ≠ 0)
    (μ : Measure E) [IsAddHaarMeasure μ] :
    ∀ᵐ y ∂μ, f y ≠ 0 := by
  borelize K
  have hm : MeasurableSet {z : K × E | f (x + z.1 • z.2) ≠ 0} :=
    (measurableSet_eq_fun (hf.continuous.comp (continuous_const.add
      (continuous_fst.smul continuous_snd))).measurable measurable_const).compl
  have hall : ∀ᵐ t : K ∂addHaar, ∀ᵐ y ∂μ, f (x + t • y) ≠ 0 := by
    refine (ae_ae_comm hm).mpr (Eventually.of_forall fun y ↦ ?_)
    obtain ⟨p, hp⟩ := hf.line x y
    have hne : p ≠ 0 := by
      intro he
      exact hx (by simpa [he] using hp 0)
    simp_rw [hp]
    rw [ae_iff]
    simpa [IsRoot] using (finite_setOfPred_isRoot hne).measure_zero addHaar
  have ht : ∀ᵐ t : K ∂addHaar, t ≠ 0 := by simp [ae_iff]
  obtain ⟨t, ht, hy⟩ := (ht.and hall).exists
  obtain ⟨δ, -, hj⟩ := exists_jacobian_add_action μ
    (fun a : Kˣ ↦ fun y ↦ (a : K) • y)
    ((Units.continuous_val.comp continuous_fst).smul continuous_snd)
    (fun _ ↦ smul_add _) (fun y ↦ one_smul K y)
    (fun _ _ _ ↦ mul_smul ..)
  have hjt := hj (Units.mk0 t ht)
  rw [ae_iff] at hy ⊢
  change μ (((Units.mk0 t ht : Kˣ).val • ·) ⁻¹'
    ((x + ·) ⁻¹' {y | ¬ f y ≠ 0})) = 0 at hy
  rw [hjt.preimage, measure_preimage_add] at hy
  exact (mul_eq_zero.mp hy).resolve_left (ENNReal.ofReal_pos.mpr (inv_pos.mpr hjt.pos)).ne'

end LinePoly

end OAI.NumberTheory.Langlands

end

/-! ## Matrix Haar -/

namespace OAI.NumberTheory.Langlands.MGL

open MeasureTheory.Langlands

variable (n : ℕ) {K : Type} [NontriviallyNormedField K] [LocalFld K]
  [MeasurableSpace K] [BorelSpace K]
  (dx : Measure K)

/-- Additive matrix measure viewed on GL. -/
def matPull : Measure (MGL n K) :=
  (matMeasure (Fin n) (Fin n) dx).comap Units.val

/-- GL Haar in matrix coordinates. -/
def matrixHaar : Measure (MGL n K) :=
  (matPull n dx).withDensity (fun g ↦ ENNReal.ofReal (detNorm g ^ n)⁻¹)

variable [IsAddHaarMeasure dx]

variable {n} in
omit [LocalFld K] [MeasurableSpace K] [BorelSpace K] in
lemma isOpenEmbedding_matrix_val :
    Topology.IsOpenEmbedding (Units.val : MGL n K → _) := by
  exact IsOpenUnits.isOpenEmbedding_unitsVal

variable {n} in
lemma measurableEmbedding_matrix_val :
    MeasurableEmbedding (Units.val : MGL n K → _) :=
  isOpenEmbedding_matrix_val.measurableEmbedding

lemma ae_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (Matrix ι ι K)) [IsAddHaarMeasure μ] :
    ∀ᵐ X ∂μ, IsUnit X := by
  have h : LinePoly (fun X : Matrix ι ι K ↦ X.det) := LinePoly.det LinePoly.entry
  simpa [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] using
    h.ae_ne_zero (x := 1) (by simp) μ

lemma preserving_matPull :
    MeasurePreserving Units.val (matPull n dx) (matMeasure (Fin n) (Fin n) dx) := by
  refine ⟨measurableEmbedding_matrix_val.measurable, ?_⟩
  rw [matPull, measurableEmbedding_matrix_val.map_comap]
  exact restrict_eq_self_of_ae_mem (ae_isUnit _)

instance : IsFiniteMeasureOnCompacts (matPull n dx) where
  lt_top_of_isCompact _ hs := by
    rw [matPull, measurableEmbedding_matrix_val.comap_apply]
    exact (hs.image Units.continuous_val).measure_lt_top

instance : IsOpenPosMeasure (matPull n dx) where
  open_pos _ hs hn := by
    rw [matPull, measurableEmbedding_matrix_val.comap_apply]
    exact IsOpenPosMeasure.open_pos _ (isOpenEmbedding_matrix_val.isOpenMap _ hs) (hn.image _)

omit [MeasurableSpace K] [BorelSpace K] in
private lemma continuous_w : Continuous (fun g : MGL n K ↦ (detNorm g ^ n)⁻¹) :=
  (continuous_detNorm.pow n).inv₀ fun g ↦ pow_ne_zero _ (detNorm_pos g).ne'

omit [IsAddHaarMeasure dx] in
lemma matrixHaar_withDensity :
    (matrixHaar n dx).withDensity (fun g ↦ ENNReal.ofReal (detNorm g ^ n)) = matPull n dx := by
  have e (g : MGL n K) : ENNReal.ofReal (detNorm g ^ n) =
      (ENNReal.ofReal (detNorm g ^ n)⁻¹)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (pow_pos (detNorm_pos g) _), inv_inv]
  rw [funext e, matrixHaar]
  exact withDensity_inv_same (continuous_w n).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun g ↦
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos (detNorm_pos g) _))).ne')
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_ne_top)

private lemma matPull_mul (g : MGL n K) :
    HasJacobian (matPull n dx) (matPull n dx) (g * ·) (detNorm g ^ n) := by
  let e := Homeomorph.mulLeft g
  refine ⟨e.measurableEmbedding, e.surjective, pow_pos (detNorm_pos _) _, ?_⟩
  apply measurableEmbedding_matrix_val.map_injective
  rw [Measure.map_smul _ Units.continuous_val.measurable.aemeasurable, (preserving_matPull n dx).map_eq,
    Measure.map_map Units.continuous_val.measurable (show Measurable (g * ·) from e.measurableEmbedding.measurable)]
  have j := jacobian_mul_left (matMeasure (Fin n) (Fin n) dx) g
  change (matPull n dx).map ((g.val * ·) ∘ Units.val) = _
  rw [← Measure.map_map j.emb.measurable Units.continuous_val.measurable,
    (preserving_matPull n dx).map_eq, j.map_eq, Fintype.card_fin]

instance : IsHaarMeasure (matrixHaar n dx) where
  toIsFiniteMeasureOnCompacts := by
    have : IsLocallyFiniteMeasure (matrixHaar n dx) :=
      IsLocallyFiniteMeasure.withDensity_ofReal (continuous_w n)
    infer_instance
  toIsOpenPosMeasure := by
    have h : matPull n dx ≪ matrixHaar n dx := by
      rw [← matrixHaar_withDensity]
      exact withDensity_absolutelyContinuous ..
    exact h.isOpenPosMeasure
  map_mul_left_eq_self g := by
    have j := matPull_mul n dx g
    have hw := (continuous_w (K := K) n).measurable.ennreal_ofReal
    ext s hs
    have hm : Measurable (s.indicator (1 : MGL n K → ℝ≥0∞)) := measurable_one.indicator hs
    rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs,
      j.emb.lintegral_map, matrixHaar,
      lintegral_withDensity_eq_lintegral_mul _ hw hm,
      lintegral_withDensity_eq_lintegral_mul _ hw (show Measurable (fun x ↦ s.indicator 1 (g * x))
        from hm.comp j.emb.measurable)]
    conv_rhs => rw [← j.smul_map]
    rw [lintegral_smul_measure, j.emb.lintegral_map, ENNReal.smul_def, smul_eq_mul,
      ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_congr fun x ↦ ?_
    rw [Pi.mul_apply, Pi.mul_apply, ← mul_assoc,
      ← ENNReal.ofReal, ← ENNReal.ofReal_mul j.pos.le, map_mul, mul_pow, mul_inv,
      mul_inv_cancel_left₀ j.pos.ne']

lemma preserving_matrixHaar :
    MeasurePreserving Units.val (matrixHaar n dx)
      ((matMeasure (Fin n) (Fin n) dx).withDensity
        (fun A ↦ ENNReal.ofReal ((modulus K A.det : ℝ) ^ n)⁻¹)) := by
  refine ⟨measurableEmbedding_matrix_val.measurable, ?_⟩
  ext s hs
  rw [matrixHaar, measurableEmbedding_matrix_val.map_apply,
    withDensity_apply _ (measurableEmbedding_matrix_val.measurable hs),
    withDensity_apply _ hs, ← (preserving_matPull n dx).map_eq,
    measurableEmbedding_matrix_val.restrict_map, measurableEmbedding_matrix_val.lintegral_map]
  rfl

lemma absolutelyContinuous_matPull (μ : Measure (MGL n K)) [IsHaarMeasure μ] :
    μ ≪ matPull n dx := by
  exact (absolutelyContinuous_isHaarMeasure μ (matrixHaar n dx)).trans
    (withDensity_absolutelyContinuous ..)

variable {n}

theorem ae_ne_zero_val {f : Matrix (Fin n) (Fin n) K → K} (hf : LinePoly f)
    {x} (hx : f x ≠ 0) (μ : Measure (MGL n K)) [IsHaarMeasure μ] :
    ∀ᵐ g ∂μ, f g.val ≠ 0 := by
  have h := (preserving_matPull n (K := K) addHaar).quasiMeasurePreserving.ae
    (hf.ae_ne_zero hx _)
  exact h.filter_mono (absolutelyContinuous_matPull n addHaar μ).ae_le

end OAI.NumberTheory.Langlands.MGL
