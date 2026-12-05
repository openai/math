module

public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.Localization.SpinRate
public import OAI.Yamabe.Localization.HolonomyFrame
public import OAI.Yamabe.Localization.EnergyHypotheses
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OAI.Yamabe.Monopole.ConfigurationPullback
import OAI.Yamabe.Monopole.EquationPullback
import OAI.Yamabe.Monopole.KineticEnergy
import OAI.Yamabe.Monopole.OrbitGauge
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import OAI.Yamabe.Monopole.ChiralAction
import OAI.Yamabe.Manifolds.BundleLinearEquiv
import OAI.Yamabe.Localization.ParallelTransport
import OAI.Yamabe.Manifolds.Bundle.CovariantDerivative
import OAI.Yamabe.Localization.HolonomyConfiguration
import OAI.Yamabe.Monopole.Operator
import OAI.Yamabe.Monopole.SpinorLiftLie
import OAI.Yamabe.Monopole.SpinCorrection
import OAI.Yamabe.Localization.SpinRateDef
import OAI.Yamabe.Monopole.SpinPositive
import OAI.Yamabe.Manifolds.Lie.LogDerivative
import OAI.Yamabe.Manifolds.Bundle.GaugeTransform
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Manifolds.ChartCalculus
import OAI.Yamabe.Monopole.EquationPullbackDef
import OAI.Yamabe.Localization.CutoffProperties
import OAI.Yamabe.Manifolds.Bundle.GaugeIsomorphisms

namespace OAI

noncomputable section

set_option maxSynthPendingDepth 8

/-! # Preliminary estimates -/

namespace Yamabe.Localization.Holonomy.DistanceEstimates
open Set Filter MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem dist_le_integral {a b : ℝ} (hab : a ≤ b) {f : ℝ → E} {g : ℝ → ℝ}
    (h : ∀ t ∈ Icc a b, ∃ v, HasDerivWithinAt f v (Icc a b) t ∧ ‖v‖ ≤ g t)
    (hi : IntervalIntegrable g volume a b) :
    dist (f b) (f a) ≤ ∫ t in a..b, g t := by
  have hd : DifferentiableOn ℝ f (Icc a b) := by
    intro t ht
    obtain ⟨v, hv, _⟩ := h t ht
    exact hv.differentiableWithinAt
  rw [dist_eq_norm_sub]
  refine norm_sub_le_integral_of_norm_deriv_le_of_le hab hd.continuousOn
    (hd.mono Ioo_subset_Icc_self) (.of_forall fun t ht ↦ ?_) hi
  obtain ⟨v, hv, hv'⟩ := h t (Ioo_subset_Icc_self ht)
  rwa [(hv.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv]

theorem dist_sq_le_integral {f : ℝ → E} {g : ℝ → ℝ}
    (h : ∀ t ∈ Icc 0 1, ∃ v, HasDerivWithinAt f v (Icc 0 1) t ∧ ‖v‖ ^ 2 ≤ g t)
    (hi : IntervalIntegrable g volume 0 1) :
    dist (f 1) (f 0) ^ 2 ≤ ∫ t in (0:ℝ)..1, g t := by
  set d := dist (f 1) (f 0) with hd
  have hh : dist ((2*d) • f 1) ((2*d) • f 0) ≤ ∫ t in (0:ℝ)..1, g t + d ^ 2 := by
    refine dist_le_integral zero_le_one (f := fun t => (2*d) • f t) ?_
      (hi.add intervalIntegrable_const)
    intro t ht
    obtain ⟨v, hv, hv'⟩ := h t ht
    refine ⟨_, hv.const_smul _, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    nlinarith only [sq_nonneg (‖v‖ - d), hv']
  rw [dist_smul₀, Real.norm_of_nonneg (by positivity), ← hd,
    intervalIntegral.integral_add hi intervalIntegrable_const, intervalIntegral.integral_const,
    sub_zero, one_smul] at hh
  nlinarith only [hh]

theorem compact_two {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {a b c : X → ℝ} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (h : ∀ x ∈ K, a x ≤ 0 → b x ≤ 0 → c x ≤ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, a x ≤ δ → b x ≤ δ → c x < ε := by
  have hs : IsCompact (K ∩ {x | ε ≤ c x}) :=
    hK.inter_right (isClosed_le continuous_const hc)
  by_cases hn : (K ∩ {x | ε ≤ c x}).Nonempty
  · obtain ⟨x, hx, hx'⟩ := hs.exists_isMinOn hn (ha.max hb).continuousOn
    have hp : 0 < max (a x) (b x) := by
      by_contra! h0
      obtain ⟨h1,h2⟩ := max_le_iff.mp h0
      exact (hε.trans_le hx.2).not_ge (h x hx.1 h1 h2)
    refine ⟨_, half_pos hp, fun y hy ha' hb' => ?_⟩
    by_contra! hy'
    exact (half_lt_self hp).not_ge ((hx' (a := y) ⟨hy, hy'⟩).trans (max_le ha' hb'))
  · exact ⟨1, one_pos, fun x hx _ _ => lt_of_not_ge (fun hx' => hn ⟨x,hx,hx'⟩)⟩

end Yamabe.Localization.Holonomy.DistanceEstimates

/-! # Uniform freeness near the regular orbit -/

namespace Yamabe.Localization.Holonomy.Transport
open scoped Yamabe.NormedInstances
open Manifolds Monopole Set Filter Topology

theorem conjugate_free
    (v : Spinor) (k : SpinGaugeGroup) (g : GaugeGroup)
    (h : ∀ a, Spinor.gauge a (SpinGaugeGroup.pos k v) = SpinGaugeGroup.pos k v → a = 1)
    (he : Spinor.gauge g v = v) : g = 1 := by
  have hfix := h (AdjointGaugeGroup.conj (SpinGaugeGroup.adj k) g) (by
    rw [← SpinGaugeGroup.pos_gauge, SpinGaugeGroup.gauge_conj, map_mul, map_inv, map_mul, SpinGaugeGroup.pos_gauge]
    change SpinGaugeGroup.pos k (Spinor.gauge g ((SpinGaugeGroup.pos k).symm _)) = _
    rw [ContinuousLinearEquiv.symm_apply_apply, he])
  have hg := SpinGaugeGroup.gauge_conj k g
  rw [hfix, map_one, eq_mul_inv_iff_mul_eq, one_mul] at hg
  exact SpinGaugeGroup.gauge_injective (by simpa using hg.symm)

/-- A compactness argument. In any combined frame, a bounded spinor
close to the regular orbit can be nearly fixed only by a gauge element
close to the identity. -/
theorem nearly_free
    {d : Spinor → ℝ} (hd : Continuous d)
    (h : ∀ v, d v = 0 → ∀ a, Spinor.gauge a v = v → a = 1)
    (L : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (v : Spinor) (k : SpinGaugeGroup) (g : GaugeGroup), ‖v‖ ≤ L →
      d (SpinGaugeGroup.pos k v) ^ 2 ≤ ε →
      dist (Spinor.gauge g⁻¹ v) v ^ 2 ≤ 2 * ε + 2 * (ε * L) ^ 2 →
      dist g 1 ≤ η := by
  let K : Set (Spinor × SpinGaugeGroup × GaugeGroup) := Metric.closedBall 0 L ×ˢ univ
  have hc : IsCompact K := (isCompact_closedBall ..).prod isCompact_univ
  let a (x : Spinor × SpinGaugeGroup × GaugeGroup) := d (SpinGaugeGroup.pos x.2.1 x.1) ^ 2
  let b (x : Spinor × SpinGaugeGroup × GaugeGroup) := dist (Spinor.gauge x.2.2⁻¹ x.1) x.1 ^ 2
  let c (x : Spinor × SpinGaugeGroup × GaugeGroup) := dist x.2.2 1
  have ha : Continuous a := (hd.comp
    ((SpinGaugeGroup.pos.smooth.comp smooth_snd.fst).cle_apply smooth_fst).continuous).pow 2
  have hb : Continuous b := (((Spinor.gauge.smooth.comp smooth_snd.snd.ginv).cle_apply smooth_fst).continuous.dist
    continuous_fst).pow 2
  have hz : ∀ x ∈ K, a x ≤ 0 → b x ≤ 0 → c x ≤ 0 := by
    rintro ⟨v,k,g⟩ _
    simpa [a,b,c, sq_nonpos_iff] using fun hv he =>
      inv_eq_one.mp (conjugate_free v k g⁻¹ (h _ hv) he)
  obtain ⟨δ,hδ,hsmall⟩ := DistanceEstimates.compact_two hc ha hb
    (continuous_snd.snd.dist continuous_const) hz hη
  let p (ε : ℝ) := 2 * ε + 2 * (ε * L)^2
  have hp : Continuous p := by unfold p; fun_prop
  obtain ⟨ε,hε,he⟩ : ∃ ε > 0, p ε < δ := by
    have h0 : p 0 < δ := by simpa [p]
    exact ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ))).and
      ((hp.continuousAt.eventually (gt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds)
      : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ p ε < δ).exists
  refine ⟨ε,hε,fun v k g hv ha' hb' => (hsmall (v,k,g)
    ⟨by simpa, trivial⟩ (ha'.trans ?_) (hb'.trans he.le)).le⟩
  refine le_trans ?_ he.le
  unfold p
  linarith [sq_nonneg (ε * L)]

end Yamabe.Localization.Holonomy.Transport

/-! # Holonomy displacement of a vector -/

namespace Yamabe.Localization.Holonomy.Transport
open scoped Yamabe.NormedInstances
open Manifolds Set MeasureTheory
open Bundle

local notation "I" => Icc (0 : ℝ) 1

variable {G : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem vector_deriv
    {D : VectorConnection ℝ V} {u : ℝ → V ≃L[ℝ] V} {v : ℝ → V}
    (hu : (1 : VectorBundle ℝ V).Parallel D u I) (hv : SmoothOn 1 v I) {x : ℝ} (hx : x ∈ I) :
    HasDerivWithinAt (fun t => (u t).symm (v t))
      ((u x).symm ((1 : VectorBundle ℝ V).covariantDerivativeWithin D v I x 1)) I x := by
  have he := covariantDerivativeWithin_potentialWithin (A := D) hx ud01 rfl (hu.smoothFrameOn x hx) (smoothSectionWithin_one.mpr (hv x hx))
  rw [one_covariantDerivativeWithin, hu.potential x hx] at he
  simp at he
  have hs := (smoothFrameOn_one.mp hu.smoothFrameOn).cle_symm.cle_apply hv
  have hd := (hs x hx).hasFDerivWithinAt_inChart
  rw [leafTargetOn_selfModel, he] at hd
  exact hd.hasDerivWithinAt

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [RegularModel X ⊤]

/-- The holonomy displacement in a representation is controlled by the
L² covariant derivative of a loop of vectors. -/
theorem displacement
    (ρ : G →G (V ≃L[ℝ] V))
    (hn : ∀ g v, ‖ρ g v‖ = ‖v‖)
    {s : Set X} (hs : UniqueDiffOnLeaves s)
    {A : Connection X G} {v : X → V} (hv : SmoothOn 1 v s)
    {γ : ℝ → X} (hj : (1 : Bundle X G).AdmissiblePath A γ I) (hm : MapsTo γ I s)
    (he : γ 1 = γ 0)
    {w : ℝ → ℝ} (hi : IntervalIntegrable w volume 0 1)
    (hle : ∀ t ∈ I,
      ‖(1 : VectorBundle X V).covariantDerivativeWithin (Connection.push ρ A) v s (γ t) (diffWithin γ I t 1)‖ ^ 2 ≤ w t) :
    dist (ρ ((1 : Bundle X G).parallelTransport A γ)⁻¹ (v (γ 0))) (v (γ 0)) ^ 2 ≤
      ∫ t in (0:ℝ)..1, w t := by
  have hu := Parallel.push (hj.horizontal (convex_Icc ..) ud01 zero01) ρ ud01
  rw [pull_one, push_one, ← Connection.pullWithin_push] at hu
  let u := (1 : Bundle X G).parallelTransportAlong A γ 0
  let f (t : ℝ) := (ρ (u t)).symm (v (γ t))
  have h0 : f 0 = v (γ 0) := by simp [f,u]
  rw [map_inv]
  conv_lhs =>
    enter [1,1,2]
    rw [← he]
  change dist (f 1) (v (γ 0)) ^ 2 ≤ _
  rw [← h0]
  refine DistanceEstimates.dist_sq_le_integral (fun t ht => ?_) hi
  refine ⟨_, vector_deriv hu (hv.comp hj.smooth_path hm) ht, ?_⟩
  have heq := covariantDerivativeWithin_pullWithin (P := 1) (A := Connection.push ρ A)
    ht ud01 hs (hj.smooth_path t ht) hm (smoothSectionWithin_one.mpr (hv _ (hm ht)))
  rw [pull_one] at heq
  rw [heq, Function.comp_apply,
    show (ρ (u t)).symm = ρ (u t)⁻¹ from (map_inv ρ _).symm, hn]
  exact hle t ht

end Yamabe.Localization.Holonomy.Transport

/-! # Almost-fixing the spinor at an anchor -/

namespace Yamabe.Localization.Holonomy.Transport
open scoped Yamabe.NormedInstances
open Manifolds Monopole Set MeasureTheory
open Bundle

local notation "I" => Icc (0 : ℝ) 1

/-- Combined action, expressed on Lie algebras. -/
theorem combined (α : Lie SO4) (A : GaugeAlgebra) :
    SpinGaugeGroup.pos.dLie (α,A) =
      Spinor.gauge.dLie A + Spinor.scalar (ImaginaryQuaternion.quat (SO4.posProj α)) := by
  have hg : Spinor.gauge = SpinGaugeGroup.pos.comp SpinGaugeGroup.gauge := SmoothGroupHom.ext fun g => (SpinGaugeGroup.pos_gauge g).symm
  have hs : SpinGaugeGroup.pos.comp SpinGaugeGroup.spin = Spinor.spin.comp (SmoothGroupHom.fst _ _) :=
    SmoothGroupHom.ext SpinGaugeGroup.pos_spin
  rw [hg, ← Spinor.dLie_spin]
  have e : (α,A) = SpinGaugeGroup.gauge.dLie A + SpinGaugeGroup.spin.dLie α := by
    rw [SpinGaugeGroup.dLie_gauge, SpinGaugeGroup.dLie_spin]
    exact Prod.ext (zero_add _).symm (add_zero _).symm
  rw [e, map_add]
  rw [SmoothGroupHom.dLie_comp, ContinuousLinearMap.comp_apply]
  congr 1
  rw [← ContinuousLinearMap.comp_apply, ← SmoothGroupHom.dLie_comp,
      hs, SmoothGroupHom.dLie_comp, SmoothGroupHom.dLie_fst]
  rfl

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [TopologicalSpace X] [Space X] in
theorem plus_one_aux : (1 : Bundle X SpinGaugeGroup).positiveSpinors = 1 :=
    push_one SpinGaugeGroup.pos

variable {q : Equation X} {z : Configuration X} {s : Set X}
variable {ε L : ℝ}

theorem nabla_sq
    (x : X) (e : E) (hv : ‖z.v x‖ ≤ L)
    (ha : ‖SO4.posProj (q.rotationConnection x e)‖ ≤ ε)
    {w : ℝ} (hn : ‖q.nablaW 1 z.A z.v s x e‖ ^ 2 ≤ w) :
    ‖(1 : VectorBundle X Spinor).covariantDerivativeWithin (Connection.push Spinor.gauge z.A) z.v s x e‖ ^ 2 ≤
      2 * w + 2 * (ε * L) ^ 2 := by
  let r := Spinor.scalar (ImaginaryQuaternion.quat (SO4.posProj (q.rotationConnection x e))) (z.v x)
  have h : q.nablaW 1 z.A z.v s x e =
      (1 : VectorBundle X Spinor).covariantDerivativeWithin (Connection.push Spinor.gauge z.A) z.v s x e + r := by
    rw [Equation.nablaW, plus_one_aux, one_covariantDerivativeWithin, one_covariantDerivativeWithin]
    change _ + SpinGaugeGroup.pos.dLie (q.rotationConnection x e, z.A x e) (z.v x) = _
    rw [combined, add_apply, ← add_assoc]
    rfl
  rw [eq_sub_iff_add_eq.mpr h.symm]
  have hr : ‖r‖ ≤ ε * L := by
    rw [Spinor.norm_scalar, ImaginaryQuaternion.norm_quat]
    exact mul_le_mul ha hv (norm_nonneg _) ((norm_nonneg _).trans ha)
  generalize q.nablaW 1 z.A z.v s x e = n at *
  apply (sq_le_sq' ?_ (norm_sub_le n r)).trans
  · nlinarith only [hn, pow_le_pow_left₀ (norm_nonneg _) hr 2, sq_nonneg (‖n‖ - ‖r‖)]
  · exact (neg_nonpos.mpr (by positivity)).trans (norm_nonneg _)

variable [RegularModel X ⊤] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem approx_loop
    (hs : UniqueDiffOnLeaves s) (hz : (1 : Bundle X SpinGaugeGroup).SmoothConfigOn ⊤ z s) (hv : ∀ x, ‖z.v x‖ ≤ L)
    {γ : ℝ → X} (hγ : Smooth ⊤ γ) (hm : MapsTo γ I s) (he : γ 1 = γ 0)
    (ha : ∀ t ∈ I, ‖SO4.posProj (q.rotationConnection (γ t) (diff γ t 1))‖ ≤ ε)
    {w : ℝ → ℝ} (hw : ContinuousOn w I)
    (hn : ∀ t ∈ I, ‖q.nablaW 1 z.A z.v s (γ t) (diff γ t 1)‖ ^ 2 ≤ w t)
    (hi : (∫ t in (0:ℝ)..1, w t) ≤ ε) :
    dist (Spinor.gauge (holonomy z.A γ)⁻¹ (z.v (γ 0))) (z.v (γ 0)) ^ 2 ≤
      2 * ε + 2 * (ε * L) ^ 2 := by
  have hg : Smooth 1 γ := hγ.of_le le_top
  have j := ((co_gau hs _).mpr (co_of_xo hz)).admissiblePath hs regularOn_one hg.smoothOn hm
  have hv' : SmoothOn 1 z.v s := by
    have := hz.v
    rw [plus_one_aux, smoothSectionOn_one] at this
    exact this.of_le le_top
  have iw : IntervalIntegrable w volume 0 1 := hw.intervalIntegrable_of_Icc zero_le_one
  refine (displacement Spinor.gauge Spinor.norm_gauge hs hv' j hm he
    (w := fun t => 2 * w t + 2 * (ε * L) ^ 2)
    ((iw.const_mul 2).add intervalIntegrable_const) ?_).trans ?_
  · intro t ht
    rw [diffWithin_eq_diff ht ud01 hg.smoothAt]
    exact nabla_sq _ _ (hv _) (ha t ht) (hn t ht)
  · rw [intervalIntegral.integral_add (iw.const_mul 2) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
        sub_zero, one_smul]
    gcongr

end Yamabe.Localization.Holonomy.Transport

/-! # Tiny positive-spin connection at an twisted almost-Kähler point -/

namespace Yamabe.Localization.Holonomy.Transport
open Manifolds Monopole Filter Topology
open scoped Yamabe.NormedInstances

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [RegularModel X ⊤] [FiniteDimensional ℝ E]
  {x : X} {v : E}

open scoped LieCharts in
omit [FiniteDimensional ℝ E] in
private lemma stationary {k : X → SO4} (hk : SmoothAt 1 k x)
    (h : diff (fun y => SO4.mat (k y)) x v = 0) :
    Lie.logDerivative k x v = 0 := by
  let c := fun e : E4 ≃L[ℝ] E4 => (e : E4 →L[ℝ] E4)
  let i := Function.invFun c
  let f := fun y => SO4.mat (k y)
  have hc : IsOpenEmbedding c := isOpenEmbedding_cle_coe
  have il : Function.LeftInverse i c := Function.leftInverse_invFun hc.injective
  have hi : SmoothAt 1 i (f x) := by
    refine smoothAt_cle_iff.mpr (smoothAt_id.congr_of_eventuallyEq ?_)
    have hf : f x ∈ Set.range c := ⟨SO4.gl (k x),rfl⟩
    filter_upwards [hc.isOpen_range.mem_nhds hf] with y hy
    obtain ⟨e,rfl⟩ := hy
    exact congrArg c (il e)

  have hf : SmoothAt 1 f x := SO4.sa_iff.mp hk
  apply SO4.injective_gl_dLie
  rw [map_zero, ← Lie.logDerivative_hom_apply SO4.gl hk,
    show (fun y => SO4.gl (k y)) = i ∘ f from
      funext fun y => (il (SO4.gl (k y))).symm]
  change diff (i ∘ f) x v = 0
  change diff f x v = 0 at h
  rw [diff_comp hi hf, ContinuousLinearMap.comp_apply, h, map_zero]

theorem tiny_spin_bound {θ : Solder X E4} {a : X → TwistedAlmostKahler E} {ε : ℝ}
    (hθ : (1 : Bundle X SO4).SmoothSolderAt ⊤ θ x) (ht : SmallSpinRateAt a θ x v ε) :
    ‖SO4.posProj (TwistedAlmostKahler.conn 1 θ a x v)‖ ≤ ε := by
  obtain ⟨e,α,r,hp,hr,hd,hα⟩ := ht
  obtain ⟨k,hk,he⟩ := hp.frame Bundle.regularAt_one hθ
  have hm : (fun y => SO4.mat (k y)) =ᶠ[𝓝 x] r := by
    filter_upwards [hr,he,hp.local_match] with y hr he hy
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨u,rfl⟩ := hy.inv.surjective w
    change SO4.gl (k y) (e y u) = (r y ∘L e y) u
    rw [← hr, ← he]
    change SO4.gl (k y) (SO4.gl (k y)⁻¹ (θ y u)) = _
    rw [map_inv]
    exact ContinuousLinearEquiv.apply_symm_apply _ _
  rw [← diff_congr hm] at hd

  let C := TwistedAlmostKahler.conn 1 θ a
  have hv : (1 : Bundle X SO4).potential k C x v = Lie.Ad SO4 (k x)⁻¹ (C x v) := by
    rw [Bundle.potential, Bundle.potentialWithin_apply, add_apply,
      show (1 : Bundle X SO4).frame x = 1 from rfl, inv_one, one_mul]
    change _ + Lie.logDerivative k x v = _
    rw [stationary ((Bundle.smoothFrameAt_one.mp hk).of_le le_top) hd, add_zero]
    rfl
  have hz : ‖ImaginaryQuaternion.Z‖ = 1 := by simp [ImaginaryQuaternion.Z]
  rw [← SO4.norm_adPos (k x)⁻¹, ← SO4.posProj_Ad, ← hv,
      hp.pot_conn Bundle.regularAt_one hθ hk he, norm_smul, hz, mul_one,
      Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (div_le_self (abs_nonneg _) (by norm_num)).trans hα

end Yamabe.Localization.Holonomy.Transport

/-! # Tiny spin in pulled frame, and distance to regular orbit -/

namespace Yamabe.Localization.Holonomy.Transport
open Manifolds Monopole Set Filter Topology
open scoped Yamabe.NormedInstances

venues X E
venues Y F

def testEqn (T : FrameTest X Y) (B : Bundle X SpinGaugeGroup) (q : Equation X) : Equation Y :=
  (q.pullW T.f T.dom).frameW (B.pull T.f).rotationBundle (1 : Bundle Y SpinGaugeGroup).rotationBundle
    (SpinGaugeGroup.rot ∘ T.k) T.dom

variable {o : Orientation X} {b : HybridGeometry X} {B : Bundle X SpinGaugeGroup} {z : Configuration X}
  {q : Equation X} {A C t : ℝ}
  {T : FrameTest X Y}

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
theorem rotationConnection_eq_of_cutoff_one (hr : Energy.EstimateHypotheses b o q B z A C t)
    {x : X} (hb : b.σ x = 1) :
    q.rotationConnection x = TwistedAlmostKahler.conn B.rotationBundle q.solderForm b.kahlerData x := by
  conv_lhs => rw [hr.associatedEquation.equation]
  dsimp only [HybridGeometry.equation]
  rw [HybridGeometry.equationCutoff_one (b := b) (x := x) (by rw [hb]; norm_num), one_smul]
  rfl

omit [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y]
    [BorelSpace Y] [Unparameterized Y] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
theorem tiny_frame
    (hr : Energy.EstimateHypotheses b o q B z A C t)
    (ht : T.Regular B)
    {y : Y} (hy : y ∈ interior T.dom)
    (hi : (diffWithin T.f T.dom y).IsInvertible)
    (hb : b.σ (T.f y) = 1) {v : F} {ε : ℝ}
    (hn : SmallSpinRateAt (TwistedAlmostKahler.mpull T.f b.kahlerData) (T.θ q.solderForm) y v ε) :
    ‖SO4.posProj ((testEqn T B q).rotationConnection y v)‖ ≤ ε := by
  let P := B.rotationBundle.pull T.f
  let R := SpinGaugeGroup.rot ∘ T.k
  let σ := q.solderForm.pull T.f
  let a := TwistedAlmostKahler.mpull T.f b.kahlerData
  have hd := interior_subset hy
  have hm := mem_interior_iff_mem_nhds.mp hy
  rw [diffWithin_of_mem _ hm] at hi
  have hf := (ht.so _ hd).smoothAt hm
  have hg : B.rotationBundle.RegularAt ⊤ (T.f y) := hr.bundle.push SpinGaugeGroup.rot _
  have hθ : B.rotationBundle.SmoothSolderAt ⊤ q.solderForm (T.f y) := hr.associatedEquation.good.solder _ (mem_univ _)
  have hp : P.RegularAt ⊤ y := hg.pull hf
  have hs : P.SmoothSolderAt ⊤ σ y :=
    (Solder.RegularAt.pull hθ (hf.of_le le_top) hi : _) -- inhibit propagation across different defeq bundles
  have hk : P.SmoothBundleMapAt 1 ⊤ R y := by
    rw [← Bundle.rotationBundle_one]
    exact ((ht.ho _ hd).push SpinGaugeGroup.rot).smoothBundleMapAt hm

  have ha : (testEqn T B q).rotationConnection y = TwistedAlmostKahler.conn 1 (σ.rotate R) a y := by
    change P.gaugeWithin (Bundle.rotationBundle 1) R (Connection.pullWithin T.f T.dom q.rotationConnection) T.dom y = _
    rw [Bundle.rotationBundle_one, Bundle.gaugeWithin_of_mem_nhds hm,
      TwistedAlmostKahler.conn_rotate a hp hs Bundle.regularAt_one hk]
    apply Bundle.gaugeWithin_congr_right
    exact Eq.trans (by
        dsimp only [Connection.pull, Connection.pullWithin]
        rw [diffWithin_of_mem _ hm, rotationConnection_eq_of_cutoff_one hr hb])
      (TwistedAlmostKahler.conn_pull b.kahlerData hg hθ hf hi).symm
  rw [ha]
  refine tiny_spin_bound (Solder.RegularWithin.rotate hs hk)
    (hn.congr_of_eventuallyEq (EventuallyEq.refl ..) ?_)
  filter_upwards [isOpen_interior.mem_nhds hy] with u hu
  dsimp only [σ, Solder.rotate, Solder.pull, Solder.pullWithin, FrameTest.θ]
  rw [diffWithin_of_mem _ (mem_interior_iff_mem_nhds.mp hu)]
  rfl

omit [FiniteDimensional ℝ F] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] [RegularModel Y ⊤] [FiniteDimensional ℝ E]
    [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
theorem exists_frame_guard
    {y : Y} (hb : b.σ (T.f y) = 1) (B : Bundle X SpinGaugeGroup) (q : Equation X) (z : Configuration X) :
    ∃ k : SpinGaugeGroup, Spinor.distRegularOrbit (SpinGaugeGroup.pos k ((T.configuration B z).v y)) ^ 2 =
      Energy.regularOrbitDensity b q z (T.f y) := by
  refine ⟨((b.kahlerData (T.f y)).lift (q.solderForm (T.f y)))⁻¹ * (T.k y)⁻¹, ?_⟩
  rw [Energy.regularOrbitDensity, HybridGeometry.energyCutoff_one (b := b) (x := T.f y) (by rw [hb]; norm_num),
    one_mul, map_mul, map_inv SpinGaugeGroup.pos (T.k y)]

  change Spinor.distRegularOrbit (SpinGaugeGroup.pos _
    ((SpinGaugeGroup.pos (T.k y)).symm (SpinGaugeGroup.pos (T.k y) (z.v (T.f y))))) ^ 2 = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl

end Yamabe.Localization.Holonomy.Transport

public section

/-! # Holonomy control at a fully calibrated reference point -/

namespace Yamabe.Localization.Holonomy
open scoped Yamabe.NormedInstances
open Manifolds Monopole
open Set

open Transport

section
venues X E
venues Y F

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] [FiniteDimensional ℝ E] in
/-- The ambient kinetic density controls the covariant derivative
in the test frame, on directions of solder norm ≤ 1. -/
private theorem nabla_frame
    {B : Bundle X SpinGaugeGroup} {z : Configuration X} {q : Equation X}
    (hB : B.Regular ⊤) (hz : B.SmoothConfig ⊤ z) (hq : Equation.RegularBackground B.rotationBundle q)
    {T : FrameTest X Y} (ht : T.Regular B)
    (hi : ∀ y ∈ T.dom, (diffWithin T.f T.dom y).IsInvertible)
    {y : Y} (hy : y ∈ T.dom) {v : F} (hv : ‖T.θ q.solderForm y v‖ ≤ 1) :
    ‖(testEqn T B q).nablaW 1 (T.configuration B z).A (T.configuration B z).v T.dom y v‖ ^ 2 ≤
      q.kineticDensity B z (T.f y) := by
  let P := B.pull T.f
  let Q := q.pullW T.f T.dom
  let Q' := testEqn T B q
  have hP : P.RegularOn ⊤ T.dom := hB.pull_smoothOn ht.so
  have hQ : Q.RegularBackgroundOn P.rotationBundle T.dom :=
    (hq.pullW ht.ud uniqueDiffOnLeaves_univ ht.so (mapsTo_univ ..) hi (hB.push SpinGaugeGroup.rot).regularOn : _)
  have hQ' : Q'.RegularBackgroundOn (1 : Bundle Y SpinGaugeGroup).rotationBundle T.dom :=
    hQ.frameW ht.ud (hP.push SpinGaugeGroup.rot) (Bundle.regularOn_one.push SpinGaugeGroup.rot) (ht.ho.push SpinGaugeGroup.rot)
  have hz1 : B.SmoothConfigOn 1 z univ := (Bundle.smoothConfigOn_univ.mpr hz).of_le le_top
  have hz' := hz1.pullWithin ht.ud uniqueDiffOnLeaves_univ (ht.so.of_le le_top) (mapsTo_univ ..)
    (hB.regularOn.of_le le_top)
  calc
    _ ≤ Q'.kinW 1 (T.configuration B z) T.dom y * Q'.metric y v v :=
      Equation.sq_norm_nablaW_le (hQ'.solder y hy).isInvertible v
    _ ≤ Q'.kinW 1 (T.configuration B z) T.dom y := by
      refine mul_le_of_le_one_right (Equation.kinW_nonneg ..) ?_
      change inner ℝ (T.θ q.solderForm y v) (T.θ q.solderForm y v) ≤ 1
      rw [real_inner_self_eq_norm_sq]
      exact pow_le_one₀ (norm_nonneg _) hv
    _ = Q.kinW P (z.pullW T.f T.dom) T.dom y :=
      Equation.kinW_actW ht.ud hy hP Bundle.regularOn_one hQ hz' ((ht.ho _ hy).of_le le_top)
    _ = _ := Equation.kinW_pullW uniqueDiffOnLeaves_univ ht.ud hy (mapsTo_univ ..) (ht.so.of_le le_top)
      (hi y hy) hB.regularOn hq hz1

end

private theorem free_reg (v : Spinor) (hv : v.distRegularOrbit = 0) (a : GaugeGroup)
    (h : Spinor.gauge a v = v) : a = 1 := by
  apply CalibratedOrbit.reg_orbit_gauge_injective (Spinor.distRegularOrbit_eq_zero.mp hv)
  dsimp only
  rw [map_one]
  exact h

open TopologicalSpace

/-- At a fully calibrated reference point, a short loop with small positive-spin rate and
small kinetic integral has small holonomy, provided the loop is based
near the regular orbit. Uniform, in terms of the spinor sup bound. -/
theorem FrameTest.anchor (L : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧
    ∀ {X : Type} [TopologicalSpace X] [Space X] [Model X E4] [RegularModel X ⊤]
      [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
      [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X]
      {Y F : Type} [TopologicalSpace Y] [Space Y] [Model Y F]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [RegularModel Y ⊤] [FiniteDimensional ℝ F]
      [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y]
      [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y]
      {o : Orientation X} {b : HybridGeometry X} {B : Bundle X SpinGaugeGroup} {z : Configuration X} {q : Equation X} {A C t : ℝ}
      (_ : Energy.EstimateHypotheses b o q B z A C t)
      {T : FrameTest X Y} (_ : T.Regular B)
      (_ : ∀ y ∈ T.dom, (diffWithin T.f T.dom y).IsInvertible)
      {γ : ℝ → Y} (_ : Smooth ⊤ γ) (_ : MapsTo γ (Icc 0 1) (interior T.dom)) (_ : γ 1 = γ 0)
      (_ : ∀ u ∈ Icc (0:ℝ) 1, b.σ (T.f (γ u)) = 1)
      (_ : ∀ u ∈ Icc (0:ℝ) 1,
        SmallSpinRateAt (TwistedAlmostKahler.mpull T.f b.kahlerData) (T.θ q.solderForm) (γ u) (Manifolds.diff γ u 1) ε)
      (_ : ∀ u ∈ Icc (0:ℝ) 1, ‖T.θ q.solderForm (γ u) (Manifolds.diff γ u 1)‖ ≤ 1)
      (_ : ∀ x, ‖z.v x‖ ≤ L)
      (_ : Energy.regularOrbitDensity b q z (T.f (γ 0)) ≤ ε)
      {w : ℝ → ℝ} (_ : ContinuousOn w (Icc 0 1))
      (_ : ∀ u ∈ Icc (0:ℝ) 1, q.kineticDensity B z (T.f (γ u)) ≤ w u)
      (_ : (∫ u in (0:ℝ)..1, w u) ≤ ε),
      dist (T.holonomy B z γ) 1 ≤ η := by
  obtain ⟨ε,hε,hfree⟩ := nearly_free Spinor.continuous_distRegularOrbit free_reg L hη
  refine ⟨ε,hε,?_⟩
  intro X _ _ _ _ _ _ _ _ _ _ Y F _ _ _ _ _ _ _ _ _ _ _ _ _
    o b B z q A C t hr T ht hi γ hγ hm he hb hn hs hv hg w hcw hw hei
  have hv' (y : Y) : ‖(T.configuration B z).v y‖ ≤ L :=
    (SpinGaugeGroup.norm_pos (T.k y) (z.v (T.f y))).le.trans (hv _)
  obtain ⟨k,hk⟩ := exists_frame_guard (hb 0 (left_mem_Icc.mpr zero_le_one)) B q z
  refine hfree _ k _ (hv' _) (hk.le.trans hg) ?_
  refine approx_loop (q := testEqn T B q) ht.ud
    (ht.configuration hr.bundle hr.config) hv' hγ (fun _ h => interior_subset (hm h))
    he ?_ hcw ?_ hei
  · exact fun u hu => tiny_frame hr ht (hm hu) (hi _ (interior_subset (hm hu))) (hb u hu) (hn u hu)
  · exact fun u hu => (nabla_frame hr.bundle hr.config hr.associatedEquation.good ht hi
      (interior_subset (hm hu)) (hs u hu)).trans (hw u hu)

end Yamabe.Localization.Holonomy

end

end

end OAI
