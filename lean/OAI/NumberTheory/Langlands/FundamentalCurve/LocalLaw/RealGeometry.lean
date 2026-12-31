module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.BallGeometry
import OAI.NumberTheory.Langlands.LieInstance
import OAI.NumberTheory.Langlands.MatLie.Realization
import OAI.NumberTheory.Langlands.LieAlg.LieHaar
import OAI.NumberTheory.Langlands.Matrix.Frobenius
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-!
# Choosing geometry at infinity
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open MeasureTheory.Langlands

open Set Filter Topology _root_.MeasureTheory Metric
open scoped _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

section Compact

variable {G : Type} [Group G] [TopologicalSpace G]
variable (R : MatLie.Realizes G) (iso : ∀ x, ‖R.d x‖ = ‖x‖)

/-- Small ball in the realization. -/
def neighborhood (r : ℝ) : Set G := R.ρ ⁻¹' closedBall 1 r

lemma neighborhood_small {U : Set G} (h : U ∈ 𝓝 1) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), neighborhood R r ⊆ U := by
  rw [R.embedding.nhds_eq_comap,map_one] at h
  obtain ⟨V,n,s⟩ := h
  exact (eventually_closedBall' n).mono fun _ e => (preimage_mono e).trans s

include iso

lemma near_exp {a b : ℝ} (ha : a < 1) (hb : 1 < b) :
    ∀ᶠ x in 𝓝 0, a * ‖x‖ ≤ dist (R.ρ (LieAlg.exp x)) 1 ∧ dist (R.ρ (LieAlg.exp x)) 1 ≤ b * ‖x‖ := by
  have e : HasFDerivAt NormedSpace.exp
      (1 : R.toEmb.Mat →L[ℝ] R.toEmb.Mat) 0 := hasFDerivAt_exp_zero
  have t : Tendsto R.d (𝓝 0) (𝓝 0) := by simpa using R.D.continuous.tendsto 0
  filter_upwards [t.eventually (e.isLittleO.def (sub_pos.mpr ha)),
    t.eventually (e.isLittleO.def (sub_pos.mpr hb))] with x h₁ h₂
  rw [R.exp_eq, dist_eq_norm]
  simp only [NormedSpace.exp_zero,sub_zero,iso] at h₁ h₂
  generalize NormedSpace.exp (R.d x) - 1 = y at *
  change ‖y - R.d x‖ ≤ _ at h₁ h₂
  constructor
  · have h := norm_sub_norm_le (R.d x) y
    rw [norm_sub_rev,iso] at h
    linarith only [h,h₁]
  · have h := norm_sub_norm_le y (R.d x)
    rw [iso] at h
    linarith only [h,h₂]

lemma sandwich₁ {a : ℝ} (ha : a ∈ Ioo 0 1) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), LieAlg.exp '' ball 0 (a*r) ⊆ neighborhood R r := by
  filter_upwards [eventually_closedBall (a:=a)
    (near_exp R iso zero_lt_one ((one_lt_inv₀ ha.1).mpr ha.2))] with r hr
  rintro _ ⟨x,hx,rfl⟩
  exact (hr (ball_subset_closedBall hx)).2.trans
    ((inv_mul_le_iff₀ ha.1).mpr (mem_ball_zero_iff.mp hx).le)

variable [IsCompactLie G]

lemma sandwich₂ {b : ℝ} (hb : 1 < b) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), neighborhood R r ⊆ LieAlg.exp '' ball 0 (b*r) := by
  obtain ⟨c,c₁,cb⟩ := exists_between hb
  have p := zero_lt_one.trans c₁
  have h := LieAlg.tendsto_log.eventually (near_exp R iso ((inv_lt_one₀ p).mpr c₁) hb)
  filter_upwards [neighborhood_small R (LieAlg.eventually_exp_log.and h),self_mem_nhdsWithin]
    with r s hr
  intro x hx
  have e := (s hx).1
  have i := (s hx).2.1
  rw [e] at i
  exact ⟨_,mem_ball_zero_iff.mpr (((inv_mul_le_iff₀ p).mp (i.trans hx)).trans_lt
    (mul_lt_mul_of_pos_right cb hr)), e⟩

lemma small_asymptotic [MeasurableSpace G] [BorelSpace G] :
    let n := Module.finrank ℝ (LieAlg G)
    ∃ (c : ℝ), 0 < c ∧
      Tendsto (fun r => (haarProb G).real (neighborhood R r) / r ^ n)
        (𝓝[>] 0) (𝓝 c) := by
  intro n
  let m (r : ℝ) := (haarProb G).real (LieAlg.exp '' ball 0 r)
  obtain ⟨c,p,h⟩ := LieAlg.haar_exp_ball_asymptotic (haarProb G)
  change Tendsto (fun r => m r / r ^ n) _ _ at h
  have limit (a : ℝ) (pa : 0 < a) :
      Tendsto (fun r => m (a*r) / r ^ n) (𝓝[>] 0) (𝓝 (c*a^n)) := by
    have t : Tendsto (a * ·) (𝓝[>] 0) (𝓝[>] 0) := (scaleFilter pa).le
    refine ((h.comp t).mul_const _).congr (fun r => ?_)
    simp [mul_pow, div_mul_eq_mul_div, mul_comm (m _)]
    field_simp
  have t : Tendsto (fun a => c*a^n) (𝓝 1) (𝓝 c) := by
    have cont : Continuous (fun a => c*a^n) := by fun_prop
    simpa using cont.tendsto 1
  refine ⟨c,p,tendsto_order.2 ⟨fun y hy => ?_,fun y hy => ?_⟩⟩
  · obtain ⟨a,ha,e⟩ := ((show ∀ᶠ a in 𝓝[<] (1:ℝ), a ∈ Ioo 0 1 from Ioo_mem_nhdsLT zero_lt_one).and
      ((t.eventually (lt_mem_nhds hy)).filter_mono nhdsWithin_le_nhds)).exists
    filter_upwards [(limit a ha.1).eventually (lt_mem_nhds e),sandwich₁ R iso ha,
      self_mem_nhdsWithin] with r hr s (pr : 0 < r)
    exact lt_of_lt_of_le hr (div_le_div_of_nonneg_right (measureReal_mono s) (pow_nonneg pr.le n))
  · obtain ⟨b,hb,e⟩ := ((show ∀ᶠ a in 𝓝[>] (1:ℝ), 1 < a from self_mem_nhdsWithin).and
      ((t.eventually (gt_mem_nhds hy)).filter_mono nhdsWithin_le_nhds)).exists
    filter_upwards [(limit b (zero_lt_one.trans hb)).eventually (gt_mem_nhds e),
      sandwich₂ R iso hb,self_mem_nhdsWithin] with r hr s (pr : 0 < r)
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (measureReal_mono s) (pow_nonneg pr.le n)) hr

end Compact

lemma besic {X Y : Type} [MetricSpace X] [MetricSpace Y] [HasBesicovitchCovering Y]
    (f : X → Y) (h : ∀ x y, dist (f x) (f y) = dist x y) :
    HasBesicovitchCovering X := by
  obtain ⟨N,τ,p,e⟩ := HasBesicovitchCovering.no_satelliteConfig (α:=Y)
  refine ⟨N,τ,p,⟨fun s => e.false ⟨fun i => f (s.c i),s.r,s.rpos,?_,?_,?_⟩⟩⟩
  · intro i j hij; simpa only [h] using s.h hij
  · intro i hi; simpa only [h] using s.hlast i hi
  · intro i hi; simpa only [h] using s.inter i hi

section Make

variable {D : Type} [Group D] [MetricSpace D] [MeasurableSpace D] [Setup D] [AtInfinity D]
variable (R : MatLie.Realizes (kerTime D)) (iso : ∀ x, ‖R.d x‖ = ‖x‖) (u : R.toEmb.Unitary)
variable (eq : ∀ x y : D, dist x y =
  max (dist (time x) (time y)) (dist (R.ρ (ang x)) (R.ρ (ang y))))

include eq iso

lemma ball_limit : ∃ c : ℝ, 0 < c ∧
    Tendsto (fun r => (ballVol D r).toReal / r ^ localDim D) (𝓝[>] 0) (𝓝 c) := by
  have := (realHyp D).compactLie
  obtain ⟨c,pos,t⟩ := small_asymptotic R iso
  unfold localDim
  refine ⟨2*c,by positivity,(t.const_mul 2).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have prod : addrHomeo D ⁻¹' closedBall 1 r = closedBall 0 r ×ˢ neighborhood R r := by
    ext ⟨s,k⟩
    change dist (addr s k) 1 ≤ r ↔ dist s 0 ≤ r ∧ dist (R.ρ k) 1 ≤ r
    rw [eq,time_addr,time_one,ang_addr,ang_one,map_one,max_le_iff]
  rw [ballVol, vol_eq_map, Measure.map_apply (addrHomeo D).measurable measurableSet_closedBall,
    prod, Measure.prod_prod, Real.volume_closedBall, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), Measure.real_def, pow_succ]
  field_simp

include u

lemma geometry : ∃ _ : BallGeometry D, ballDim D = localDim D := by
  refine ⟨⟨?_,besic (fun x : D => (time x, R.ρ (ang x))) (fun x y => (eq x y).symm),
    ?_,?_,localDim D,Nat.succ_pos _,ball_limit R iso eq⟩,rfl⟩
  · constructor
    intro x r
    exact (isProperMap_time.isCompact_preimage (isCompact_closedBall (time x) r))
      |>.of_isClosed_subset isClosed_closedBall (fun y hy => by
        rw [mem_closedBall,eq] at hy; exact (max_le_iff.mp hy).1)
  · intro x y z
    rw [eq,eq y z]
    simp only [time_mul, dist_add_left]
    simp only [ang_mul, map_mul, dist_eq_norm, ← mul_sub]
    rw [Matrix.frobenius_norm_unitary_mul (u _)]
  · intro x y z
    rw [eq,eq x y]
    simp only [time_mul, dist_add_right]
    simp only [ang_mul, map_mul, dist_eq_norm, ← sub_mul]
    rw [Matrix.frobenius_norm_mul_unitary _ (u _)]

end Make

public theorem ballReduction : BallReduction := by
  intro P h D _ _ _ _ _
  have := (realHyp D).compactLie
  obtain ⟨R,iso,u⟩ := MatLie.exists_preferred (kerTime D)
  specialize u (IsCompactLie.unitary_embedding _)
  let f (x : D) := (time x, R.ρ (ang x))
  have e : IsEmbedding f :=
    (IsEmbedding.id.prodMap R.embedding).comp (addrHomeo D).symm.isEmbedding
  let : MetricSpace D :=
    (MetricSpace.induced f e.injective inferInstance).replaceTopology e.eq_induced
  obtain ⟨_,dim⟩ := geometry R iso u (fun _ _ => rfl)
  exact h D dim

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
