module

public import OAI.NumberTheory.Langlands.Tensor.ReductionAPI
public import OAI.NumberTheory.Langlands.Tensor.ResultsAdelic
public import OAI.NumberTheory.Langlands.Tensor.PlacementAPI
public import OAI.NumberTheory.Langlands.LocalFieldIntegers
import OAI.NumberTheory.Langlands.Tensor.Price.Translation

/-!
# Consolidated reduction corollary

P1 `tensor:reduction`. Purely about any nonarchimedean or
trivial metric prices on Euclidean space; applies in
particular to the geometric/global price and local finite-place
prices in `tensor:adelic`. Uses the usual residue map on the
integer subring of a nonarchimedean normed field.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor

open IsLocalRing MeasureTheory

namespace Price

/-- Joint convexity along segments of placements. -/
def JointConvex {X K} [PseudoMetricSpace X] [Field K] (p : Price X K) : Prop :=
  ∀ {Y α} [Finite α] (A : Format Y α) (t : α → K) (x y z : Y → X)
    {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
    (∀ i, dist (x i) (z i) = b * dist (x i) (y i)) →
    (∀ i, dist (z i) (y i) = a * dist (x i) (y i)) →
    p.eval (A.map z) t ≤ ↑a * p.eval (A.map x) t + ↑b * p.eval (A.map y) t

theorem MetricLaw.jointConvex {X K} [PseudoMetricSpace X] [Field K] [PlacementAPI]
    {p : Price X K} {τ} (law : p.MetricLaw τ) (hna : τ.side = 0) : p.JointConvex := by
  intro Y α _ A t x y z a b ha hb hab hx hy
  simp_rw [← law.gap_eq] at hx hy
  exact law.eval_convex hna A t x y z ha hb hab hx hy

variable {X K : Type} [NormedAddCommGroup X]

def EuclideanMotion [Field K] (p : Price X K) : Prop :=
  p.JointConvex ∧ ∀ g ∈ translations X, p.along g = p

variable [NormedSpace ℝ X]

/-- Also admits geometric reduction via radial limit.
See `Reduction.tendsto_eval`. -/
def Reduces [NormedField K] [IsUltrametricDist K] (p : Price X K) (τ : Tariff K) : Prop :=
  p.EuclideanMotion ∧ ∃ q : Price X (resField K), q.GaussianLaw .trivial ∧
    q.EuclideanMotion ∧
    p.Reduction τ (algebraMap (integers K) K) (residue (integers K)) q

theorem MetricLaw.euclideanMotion [PlacementAPI] [Field K]
    {p : Price X K} {τ} (law : p.MetricLaw τ) (hna : τ.side = 0) : p.EuclideanMotion := by
  have hf : p.FlatGap τ := by
    constructor
    · intro z x y
      rw [law.gap_eq, law.gap_eq, dist_add_left]
    · intro a x y
      rw [law.gap_eq, law.gap_eq, dist_smul₀, Real.norm_eq_abs]
  refine ⟨law.jointConvex hna, ?_⟩
  rintro _ ⟨v,rfl⟩
  refine Price.ext (fun A t => ?_)
  rw [along_eval]
  dsimp only
  rw [show (· + v) = (v + ·) from funext (fun x => add_comm x v)]
  exact law.eval_shift hna hf v A t

theorem MetricLaw.reduces [PlacementAPI] [ReductionAPI] [WidthAPI]
    [NormedField K] [IsUltrametricDist K]
    {p : Price X K} {τ} (law : p.MetricLaw τ) (hna : τ.side = 0) (he : ∀ x, τ.abs x = ‖x‖) :
    p.Reduces τ := by
  have radial : p.GapRadial τ := {
    one_smul := one_smul ℝ
    zero_smul := zero_smul ℝ
    mul_smul _ _ x := mul_smul _ _ x
    homog h x y := by rw [law.gap_eq, law.gap_eq, dist_smul₀, Real.norm_of_nonneg h]
    radial _ _ x := by
      rw [law.gap_eq, law.gap_eq, dist_zero_left, dist_eq_norm, ← sub_smul, norm_smul]
      rfl }
  have res : τ.Residue (algebraMap (integers K) K) (residue (integers K)) :=
    ⟨residue_surjective,fun x => by rw [he]; exact integers.norm_le_one x,
      fun x => by rw [he,residue_eq_zero_iff]; exact integers.mem_maximalIdeal⟩
  obtain ⟨q,r⟩ := law.exists_reduction hna radial res
  have hq : q.MetricLaw .trivial := ⟨r.law,fun x y => (r.gap_eq x y).trans (law.gap_eq ..)⟩
  exact ⟨law.euclideanMotion hna,q,hq.gaussianLaw rfl,hq.euclideanMotion rfl,r⟩

end Price

variable {K : Type} [Field K] [NumberField K]

theorem Venue.finite_side {v : FinPlace K} (V : Venue v.toPlace) :
    V.tariff.side = 0 := V.realizes.compatible.side

instance {v : FinPlace K} (V : Venue v.toPlace) : IsUltrametricDist V.L := by
  have na := V.tariff.isNonarchimedean V.finite_side
  constructor
  intro x y z
  simpa only [sub_add_sub_cancel, V.abs, dist_eq_norm] using na (x-y) (y-z)

/-- Consolidated `tensor:reduction`. Apply to geometric and local
laws given by `AdelicComparison`. -/
def EuclideanReduction : Prop :=
  ∀ {X K} [NormedAddCommGroup X] [NormedSpace ℝ X] [Field K] [NumberField K]
    {H : Price X K}, H.GaussianLaw .trivial →
    H.EuclideanMotion ∧
    ∀ {v : FinPlace K} {V : Venue v.toPlace} {μ : ProbabilityMeasure (Price X V.L)},
      AdelicComparison.Local H V μ →
      ∀ q ∈ μ.toMeasure.support, q.Reduces V.tariff ∧
        ∀ r (hr : 0 < r), (q.rescale r).Reduces (V.tariff.times r hr)

theorem EuclideanReduction.from_api [PlacementAPI] [ReductionAPI] [WidthAPI] :
    EuclideanReduction := by
  intro X K _ _ _ _ H h
  refine ⟨h.euclideanMotion rfl, ?_⟩
  intro v V μ loc q hq
  exact ⟨(loc.unit q hq).reduces V.finite_side V.abs,
    fun r hr => (loc.scaled q hq r hr).reduces
      (by rw [Tariff.times_side,V.finite_side,mul_zero])
      (by rw [Tariff.times_abs]; exact V.abs)⟩

end OAI.NumberTheory.Langlands.Tensor
