module

public import OAI.NumberTheory.Langlands.LMS.Disintegration.Geometry
public import OAI.NumberTheory.Langlands.LMS.JAPI
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Average charge of a common solar source

As in `RaysAgg.RayProof`, dominated convergence; here directly for a common source.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS

open MeasureTheory _root_.Filter Topology

universe u

variable {C : Ac.{u}} [Tensor C] [Rows C] {A : Row C}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S G : LMS C} [G.Cone] {L : Ω → LMS C}
    (d : Disintegration S μ L) (f : G.Solar S) (l : ∀ i, G.Solar (L i))

omit [IsProbabilityMeasure μ] in
lemma Average.of_dominated {ι : Type*} {p : Filter ι} [p.NeBot] [p.IsCountablyGenerated]
    {a : ι → ℝ} {u : ι → Ω → ℝ} (h : ∀ t, Average μ (a t) (u t))
    {b : ℝ} (ha : Tendsto a p (𝓝 b)) {v : Ω → ℝ}
    (hv : ∀ i, Tendsto (fun t => u t i) p (𝓝 (v i)))
    {g : Ω → ℝ} (hi : Integrable g μ) (hle : ∀ᶠ t in p, ∀ i, ‖u t i‖ ≤ g i) :
    Average μ b v := by
  have hm t := (h t).integrable.1
  constructor
  · exact hi.mono' (aestronglyMeasurable_of_tendsto_ae _ hm (.of_forall hv))
      (.of_forall fun i => le_of_tendsto (hv i).norm (hle.mono fun _ hh => hh i))
  · exact tendsto_nhds_unique
      (tendsto_integral_filter_of_dominated_convergence _ (.of_forall hm)
        (hle.mono fun _ hh => .of_forall hh) hi (.of_forall hv))
      (ha.congr fun t => (h t).integral_eq.symm)

private lemma charge_bound (x : G A) (z : S A) {t} (ht : 1 ≤ t) :
    ‖(t^2 * dist x 0 ^ 2 - dist (f (dilate t x)) z ^ 2) / (2*t)‖ ≤
      dist x 0 ^ 2 + dist z 0 ^ 2 := by
  have h := abs_pairing_le (f (dilate t x)) z
  have hp : 0 < t := lt_of_lt_of_le zero_lt_one ht
  rw [pairing,f.dist_zero,dist_dilate_zero _ hp.le,abs_le] at h
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (show 0 < 2*t by positivity),
    div_le_iff₀ (by positivity),abs_le]
  constructor <;> nlinarith only [h, mul_nonneg hp.le (sq_nonneg (dist x 0 - dist z 0)),
    mul_nonneg hp.le (sq_nonneg (dist x 0)),mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg (dist z 0)),
    sq_nonneg (dist z 0)]

lemma Disintegration.average_charge [JTheory.{u}]
    (hf : ∀ a : G A, d.Rel (f a) (fun i => l i a))
    (x : G A) {z : S A} {g} (hz : d.Rel z g) :
    Average μ (f.J x z) (fun i => (l i).J x (g i)) := by
  refine Average.of_dominated ?_ (f.laws.J_seq ..) (fun i => (l i).laws.J_seq ..)
    ((integrable_const (dist x 0 ^ 2)).add hz.avg_dist_zero_sq.integrable)
    ((eventually_ge_atTop 1).mono fun t ht i => charge_bound _ _ _ ht)
  exact fun t => ((Average.const _).sub ((hf _).avg_dist_sq hz)).div_const _

end OAI.NumberTheory.Langlands.LMS
