module

public import OAI.NumberTheory.Langlands.LMS.AggregateAPI
public import OAI.NumberTheory.Langlands.LMS.Scalar
public import OAI.NumberTheory.Langlands.LMS.Family
import OAI.NumberTheory.Langlands.LMS.Average
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Adjoining all scalar points to an aggregate

In the case of scalar samples (`UnitScalar`), an aggregate extends to an
aggregate containing a full L² of unit points.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace OAI.NumberTheory.Langlands.LMS

namespace Disintegration

universe u v

section

variable {C : Ac} [Tensor C] [Rows C] {Ω : Type*} [MeasurableSpace Ω]
  {S : LMS C} {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Ω → LMS C}
  {A : Row C} {B D : Row C}

/-- Finite measurable pasting. -/
inductive IsStep (d : Disintegration S μ L) (A : Row C) : (∀ i, L i A) → Prop
  | basic {f} : d.Represents f → IsStep d A f
  | ite {f g} {e : Set Ω} [DecidablePred (· ∈ e)] : MeasurableSet e →
      IsStep d A f → IsStep d A g → IsStep d A (fun i => if i ∈ e then f i else g i)

namespace IsStep

variable {d : Disintegration S μ L}

theorem map {f} (hf : d.IsStep A f) (op : ∀ i, L i A → L i B)
    (h : ∀ ⦃x⦄, d.Represents x → d.IsStep _ (fun i => op i (x i))) :
    d.IsStep _ (fun i => op i (f i)) := by
  induction hf with
  | basic hf => exact h hf
  | ite he _ _ ih jh =>
    simp_rw [apply_ite (op _)]
    exact .ite he ih jh

theorem map₂ {f g} (hf : d.IsStep A f) (hg : d.IsStep B g)
    (op : ∀ i, L i A → L i B → L i D)
    (h : ∀ ⦃x y⦄, d.Represents x → d.Represents y → d.Represents (fun i => op i (x i) (y i))) :
    d.IsStep _ (fun i => op i (f i) (g i)) :=
  hf.map (fun i a => op i a (g i)) fun x hx =>
    hg.map (fun i => op i (x i)) fun _ hy => .basic (h hx hy)

theorem integrable_app {f} (hf : d.IsStep A f) (op : ∀ i, L i A → ℝ)
    (h : ∀ ⦃x⦄, d.Represents x → Integrable (fun i => op i (x i)) μ) :
    Integrable (fun i => op i (f i)) μ := by
  induction hf with
  | basic hf => exact h hf
  | ite he _ _ ih jh =>
    simp_rw [apply_ite (op _)]
    exact Integrable.piecewise he ih.integrableOn jh.integrableOn

end IsStep

theorem step_inputs (d : Disintegration S μ L) : AggregateInputs μ L d.IsStep where
  zero A := .basic (d.rel_zero A).represents
  shift hf t := hf.map (fun _ x => shift x t) (fun _ hx => .basic (hx.rel_lift.shift t).represents)
  act e _ hf := hf.map _ (fun _ hx => .basic (hx.rel_lift.act e).represents)
  sum h _ _ hf hg := hf.map₂ hg _ (fun _ _ hx hy => (hx.rel_lift.sum hy.rel_lift h).represents)
  mul hf hg := hf.map₂ hg _ (fun _ _ hx hy => (hx.rel_lift.mul hy.rel_lift).represents)
  integrable_dist_sq {_ _ g} hf hg :=
    hf.integrable_app (fun i a => dist a (g i) ^ 2) fun x hx =>
      hg.integrable_app (fun i a => dist (x i) a ^ 2) fun _ hy =>
        hx.rel_lift.integrable_dist_sq hy.rel_lift

theorem exists_embedding (d : Disintegration S μ L) {T : LMS C} (d' : Disintegration T μ L)
    (h : ∀ {A : Row C} (x : S A), d'.Represents (d.rep x)) :
    ∃ e : S.Embedding T, ∀ {A : Row C} (x : S A), d'.Rel (e x) (d.rep x) := by
  choose f hf using @h
  exact ⟨{
    toFun := @f
    dist_map := fun x y => (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
      (((hf x).integral_dist_sq (hf y)).symm.trans (d.integral_dist_sq x y))
    map_zero := fun A => ((hf _).congr (d.rep_zero A)).uniq (d'.rel_zero A)
    map_act := fun e x => ((hf _).congr (d.rep_act e x)).uniq ((hf x).act e)
    map_shift := fun x t => ((hf _).congr (d.rep_shift x t)).uniq ((hf x).shift t)
    map_sum := fun k x y => ((hf _).congr (d.rep_sum k x y)).uniq ((hf x).sum (hf y) k)
    map_mul := fun x y => ((hf _).congr (d.rep_mul x y)).uniq ((hf x).mul (hf y))
  }, @hf⟩

end

/-- Extend the system so every square-integrable real function is a unit point. -/
theorem exists_scalars_extension [HaveAggregation.{u,v}]
    {C : Ac.{max u v}} [Tensor C] [Rows C] {Ω : Type v} [MeasurableSpace Ω]
    {S : LMS C} {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Ω → LMS C}
    (d : Disintegration S μ L) (hL : ∀ i, UnitScalar (L i)) :
    ∃ (T : LMS C) (e : S.Embedding T) (d' : Disintegration T μ L),
      (∀ {A} (x : S A), d'.Rel (e x) (d.rep x)) ∧ d'.Scalars := by
  classical
  obtain ⟨T, d', h⟩ := exists_aggregate d.step_inputs
  obtain ⟨e, he⟩ := d.exists_embedding d' fun x => h (.basic (d.rel_rep x).represents)
  refine ⟨T, e, d', he, d'.scalars_of_indicator hL (fun c s hs => h ?_)⟩
  simp_rw [Set.indicator, apply_ite (shift _), shift_zero]
  exact .ite hs (.basic (d.scalar_const c)) (.basic (d.rel_zero 1).represents)

end Disintegration
end OAI.NumberTheory.Langlands.LMS

end

/-!
# Reflection test for evaluated rank coordinates

Paper 1 `realization:Q:eval`. We need a modest amount of reflection in
order to realize scalar multiples of rank coordinates as **unit points**:
only one old row point at a time needs to be probed, and two distances
suffice in each test.

Indeed, for real c, the score of a unit point in such a test is an
affine combination with coefficients c, 1−c of two squared distances.
After evaluation it has a unique minimizer, namely c times the evaluated
coordinate. After extension this score to be minimized can be minimized
exactly, so reflection attains the same expected score.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace OAI.NumberTheory.Langlands.LMS

universe u v

section

variable {C : Ac} [Tensor C] [Rows C] {Ω : Type*} [MeasurableSpace Ω]
  {S : LMS C} {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Ω → LMS C}
  {A : Row C}

/-- Cross-distance between a row point and a unit point. -/
noncomputable def probeDist (S : LMS C) (x : S A) (z : S 1) : ℝ :=
  dist (S.mul z 0) (S.mul 0 x)

/-- Every bounded unit point in an extension can be matched in two distances
over a designated row point `x`. -/
def UnitReturns (S : LMS C) (x : S A) : Prop :=
  ∀ {T : LMS C} (e : S.Embedding T) (z : T 1), IsScalarBound 0 z →
    ∃ y : S 1, dist y 0 = dist z 0 ∧ S.probeDist x y = T.probeDist (e x) z

namespace Disintegration

private noncomputable def score (c : ℝ) (x : S A) (z : S 1) : ℝ :=
  (1-c) * dist z 0 ^ 2 + c * S.probeDist x z ^ 2

private theorem score_shift (c t : ℝ) (x : S A) :
    score c x (shift 0 t) =
      (t - c * rk x)^2 + (c * dist 0 x ^ 2 - (c * rk x)^2) := by
  rw [score, probeDist, shift_mul, BTMetric.dist_shift_left_sq, BTMetric.dist_shift_left_sq,
    S.dist_mul_right, rk_mul, rk_mul]
  simp
  ring

private theorem avg_score {d : Disintegration S μ L} {x : S A} {z : S 1} {f g}
    (hx : d.Rel x f) (hz : d.Rel z g) (c : ℝ) :
    Average μ (score c x z) (fun i => score c (f i) (g i)) := by
  have avg {A : Row C} {x y : S A} {f g} (hx : d.Rel x f) (hy : d.Rel y g) :
      Average μ (dist x y ^ 2) (fun i => dist (f i) (g i) ^ 2) :=
    ⟨hx.integrable_dist_sq hy, hx.integral_dist_sq hy⟩
  exact ((avg hz (d.rel_zero _)).const_mul (1-c)).add
    ((avg (hz.mul (d.rel_zero _)) ((d.rel_zero _).mul hx)).const_mul c)

end Disintegration

end

namespace Disintegration

variable {C : Ac.{max u v}} [Tensor C] [Rows C] {Ω : Type v} [MeasurableSpace Ω]
  {S : LMS C} {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Ω → LMS C}
  {A : Row C}

theorem scalar_rk [HaveAggregation.{u,v}] (d : Disintegration S μ L) (hL : ∀ i, (L i).UnitScalar)
    (c : ℝ) (x : S A) (hx : S.UnitReturns x) {f : Ω → ℝ}
    (hf : ∀ i, f i = c * rk (d.rep x i))
    (hm : MemLp f 2 μ) (hb : ∃ r, ∀ᵐ i ∂μ, |f i| ≤ r) :
    d.Scalar f := by
  obtain ⟨T, e, d', he, hd⟩ := d.exists_scalars_extension hL
  obtain ⟨z, hz⟩ := hd f hm
  obtain ⟨y, hyn, hyp⟩ := hx e z (hz.scalarBound hb)
  let g (i : Ω) := rk (d.rep y i)
  have hy : d.Rel y (fun i => shift 0 (g i)) := .of_forall fun i => hL i _
  have hae : Average μ 0 (fun i => (g i - f i)^2) := by
    have eq : score c x y - score c (e x) z = 0 := by rw [score, score, hyn, hyp, sub_self]
    rw [← eq]
    refine ((avg_score (d.rel_rep x) hy c).sub (avg_score (he x) hz c)).congr
      (.of_forall fun i => ?_)
    dsimp only
    rw [score_shift, score_shift, hf]
    ring
  refine ⟨y, hy.congr ?_⟩
  filter_upwards [(hae.zero_iff (.of_forall fun _ => sq_nonneg _)).mp rfl] with i hi
  rw [sub_eq_zero.mp (sq_eq_zero_iff.mp hi)]

end Disintegration
end OAI.NumberTheory.Langlands.LMS

end

/-!
# L² density of unit points

By the lattice Stone–Weierstrass theorem and radon regularity.
Combined with the score identity from `Score`, we obtain the
criterion for evaluation and pasting (Paper 1 realization Q):
enough row points passing the unit probe test.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace OAI.NumberTheory.Langlands.LMS

universe u v

variable {C : Ac.{max u v}} [Tensor C] [Rows C] {Ω : Type v} [MeasurableSpace Ω]
  {S : LMS C} {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Ω → LMS C}
  {A : Row C}

namespace Disintegration

variable [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω]
  [BorelSpace Ω] [μ.WeaklyRegular]

theorem scalars_of_returns [HaveAggregation.{u,v}] (d : Disintegration S μ L)
    (hL : ∀ i, (L i).UnitScalar)
    (h : ∀ i j : Ω, i ≠ j → ∃ (A : Row C) (x : S A), S.UnitReturns x ∧
      Continuous (fun k => rk (d.rep x k)) ∧ rk (d.rep x i) ≠ rk (d.rep x j)) :
    d.Scalars := by
  let W := {f : C(Ω, ℝ) | d.Scalar f}
  have hs : W.SeparatesPointsStrongly := by
    intro φ i j
    by_cases he : i = j
    · cases he
      exact ⟨.const Ω (φ i), d.scalar_const (φ i), rfl, rfl⟩
    obtain ⟨A, x, hr, hc, hne⟩ := h i j he
    let r k := rk (d.rep x k)
    let a := (φ i - φ j) / (r i - r j)
    let f : C(Ω, ℝ) := ⟨fun k => a * r k, continuous_const.mul hc⟩
    have hm : MemLp (⇑f) 2 μ :=
      (Lp.memLp (ContinuousMap.toLp 2 μ ℝ f)).ae_eq (ContinuousMap.coeFn_toLp μ _)
    have hf : d.Scalar f := d.scalar_rk hL a x hr (fun _ => rfl) hm
      ⟨‖f‖, .of_forall fun _ => f.norm_coe_le_norm _⟩
    refine ⟨f + (.const Ω (φ j - f j)), hf.add (d.scalar_const _), ?_, ?_⟩
    · change a * r i + (φ j - a * r j) = φ i
      have ha : a * (r i - r j) = φ i - φ j :=
        div_mul_cancel₀ _ (sub_ne_zero.mpr hne)
      linarith
    · change f j + (φ j - f j) = φ j
      ring
  have hd : closure W = ⊤ :=
    ContinuousMap.sublattice_closure_eq_top W ⟨0, d.scalar_const 0⟩
      (fun _ hf _ hg => Scalar.inf hf hg) (fun _ hf _ hg => Scalar.sup hf hg) hs
  have hw : W ⊆ (ContinuousMap.toLp 2 μ ℝ) ⁻¹' {f | d.Scalar f} :=
    fun f hf => Scalar.congr hf (ContinuousMap.coeFn_toLp μ f).symm
  intro f hf
  refine Scalar.congr ?_ hf.coeFn_toLp
  refine (ContinuousMap.toLp_denseRange ℝ μ ℝ (by norm_num)).induction_on
    (hf.toLp f) (d.isClosed_scalar hL) (fun g => ?_)
  exact closure_minimal hw ((d.isClosed_scalar hL).preimage (ContinuousMap.toLp 2 μ ℝ).continuous)
    (show g ∈ closure W by rw [hd]; trivial)

end Disintegration
end OAI.NumberTheory.Langlands.LMS

end
