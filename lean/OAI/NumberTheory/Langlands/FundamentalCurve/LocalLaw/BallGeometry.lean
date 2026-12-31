module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.RealBase
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.LowerDensity

/-!
# Assumptions on metric for ball measurements
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open Set Metric Filter Topology _root_.MeasureTheory
open scoped Pointwise ENNReal

variable {D : Type} [Group D] [MetricSpace D] [MeasurableSpace D] [Setup D]

variable (D) in
def ballVol (r : ℝ) := vol (closedBall (1:D) r)

/-- Local geometry for the small-ball argument. -/
class BallGeometry (D : Type) [Group D] [MetricSpace D] [MeasurableSpace D] [Setup D] where
  proper : ProperSpace D
  besicovitch : HasBesicovitchCovering D
  left (x y z : D) : dist (x*y) (x*z) = dist y z
  right (x y z : D) : dist (x*z) (y*z) = dist x y
  ballDim : ℕ
  pos : 0 < ballDim
  asymptotic : ∃ c : ℝ, 0 < c ∧
    Tendsto (fun r => (ballVol D r).toReal / r ^ ballDim) (𝓝[>] 0) (𝓝 c)

attribute [scoped instance] BallGeometry.proper BallGeometry.besicovitch

export BallGeometry (ballDim)

variable [BallGeometry D]

lemma dist_inv_eq (x y : D) : dist x⁻¹ y⁻¹ = dist x y := by
  rw [← BallGeometry.left x, mul_inv_cancel, ← BallGeometry.right _ _ y,
    one_mul, inv_mul_cancel_right, dist_comm]

lemma inv_closedBall (x : D) (r : ℝ) :
    (closedBall x r)⁻¹ = closedBall x⁻¹ r := by
  ext y
  change dist y⁻¹ x ≤ r ↔ dist y x⁻¹ ≤ r
  rw [← dist_inv_eq,inv_inv]

lemma mul_closedBall (x y : D) (r s : ℝ) :
    closedBall x r * closedBall y s ⊆ closedBall (x*y) (r+s) := by
  rintro _ ⟨a,ha,b,hb,rfl⟩
  refine (dist_triangle _ (x*b) _).trans ?_
  rw [BallGeometry.left,BallGeometry.right]
  exact add_le_add ha hb

lemma vol_closedBall (x : D) (r : ℝ) : vol (closedBall x r) = ballVol D r := by
  have e : (x * ·) ⁻¹' closedBall x r = closedBall (1:D) r := by
    ext y
    change dist (x*y) x ≤ r ↔ dist y 1 ≤ r
    rw [← BallGeometry.left x y 1,mul_one]
  exact (measure_preimage_mul vol x (closedBall x r)).symm.trans (congrArg _ e)

variable (D)

lemma ballDim_ne : ballDim D ≠ 0 := BallGeometry.pos.ne'

omit [BallGeometry D] in
lemma ballVol_pos {r : ℝ} (hr : 0 < r) : 0 < ballVol D r :=
  Measure.measure_pos_of_mem_nhds _ (closedBall_mem_nhds _ hr)

lemma ballVol_fin (r : ℝ) : ballVol D r ≠ ∞ :=
  (isCompact_closedBall ..).measure_lt_top.ne

lemma scaleFilter {u : ℝ} (hu : 0 < u) :
    map (u * ·) (𝓝[>] 0) = 𝓝[>] 0 := by
  calc
    _ = map (u * ·) (comap (u * ·) (𝓝[>] 0)) := by rw [comap_mulLeft_nhdsGT_zero hu]
    _ = _ := map_comap_of_surjective (fun x => ⟨x/u, mul_div_cancel₀ x hu.ne'⟩) _

lemma ballVol_scale {u : ℝ} (hu : 0 < u) :
    Tendsto (fun r => ballVol D (u*r) / ballVol D r) (𝓝[>] 0)
      (𝓝 ((ENNReal.ofReal u) ^ ballDim D)) := by
  obtain ⟨c,pos,t⟩ := BallGeometry.asymptotic (D:=D)
  have t' : Tendsto (fun r => (ballVol D (u*r)).toReal / (ballVol D r).toReal) (𝓝[>] 0)
      (𝓝 (u ^ ballDim D)) := by
    have f : Tendsto (u * ·) (𝓝[>] 0) (𝓝[>] 0) := (scaleFilter hu).le
    have b := ((t.comp f).div t pos.ne').const_mul (u ^ ballDim D)
    rw [div_self pos.ne', mul_one] at b
    refine b.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    simp only [Pi.div_apply,Function.comp_apply,mul_pow]
    field_simp
  rw [← ENNReal.ofReal_pow hu.le]
  refine (ENNReal.tendsto_ofReal t').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos (ballVol_pos D hr).ne' (ballVol_fin D r))]
  simp [ballVol_fin]

lemma liminf_mul_eq {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → ℝ≥0∞} {a : ℝ≥0∞}
    (h : Tendsto f l (𝓝 a)) (pos : a ≠ 0) (fin : a ≠ ∞) (g : ι → ℝ≥0∞) :
    liminf (fun i => f i * g i) l = a * liminf g l := by
  apply le_antisymm
  · rw [← h.limsup_eq]
    exact ENNReal.liminf_mul_le (Or.inl (by rwa [h.limsup_eq])) (Or.inl (by rwa [h.limsup_eq]))
  · rw [← h.liminf_eq]
    exact ENNReal.le_liminf_mul

variable {D}

/-- Rescaled mass, with common denominator. -/
def ratio (μ : Measure D) (x : D) (u r : ℝ) :=
  μ (closedBall x (u*r)) / ballVol D r

lemma liminf_ratio (μ : Measure D) (x : D) {u : ℝ} (hu : 0 < u) :
    liminf (ratio μ x u) (𝓝[>] 0) = (ENNReal.ofReal u) ^ ballDim D * low μ vol x := by
  let g := fun r => μ (closedBall x r) / vol (closedBall x r)
  have e : low μ vol x = liminf (fun r => g (u*r)) (𝓝[>] 0) := by
    change liminf g _ = _
    conv_lhs => rw [← scaleFilter hu]
    simp only [liminf,map_map,Function.comp_def]
  rw [e, ← liminf_mul_eq (ballVol_scale D hu)
    (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hu).ne')
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  apply liminf_congr
  filter_upwards [self_mem_nhdsWithin] with r hr
  dsimp [ratio,g]
  rw [vol_closedBall, div_eq_mul_inv (ballVol _ _), mul_right_comm, ENNReal.mul_div_cancel
    (ballVol_pos D (mul_pos hu hr)).ne' (ballVol_fin D _), div_eq_mul_inv]

/-- Can reduce any real-place problem to presence of this geometry. -/
def BallReduction : Prop :=
  ∀ (P : ∀ (D : Type) [Group D] [TopologicalSpace D] [MeasurableSpace D]
      [Setup D] [AtInfinity D], Prop),
    (∀ (D : Type) [Group D] [MetricSpace D] [MeasurableSpace D]
      [Setup D] [AtInfinity D] [BallGeometry D], ballDim D = localDim D → P D) →
    ∀ (D : Type) [Group D] [TopologicalSpace D] [MeasurableSpace D]
      [Setup D] [AtInfinity D], P D

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
