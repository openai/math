module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveExpansion
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.HPlot
import OAI.NumberTheory.Transcendence.MixedTate.Rankin.Domain
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Uniformization and disks

Let H be a finite index neat subgroup of SL₂(ℤ) (e.g. contained in
Γ₁(M), M≥5, or Γ(M), M≥3).
On any compact smooth curve with an open ℍ / H and finite frontier,
disk parameters for cusps.

The cusp q-disk of the correct width is a chart on the punctured disk
near 0 by elementary fundamental domain calculations. It has no cluster
points in the open as q → 0. So by connectedness it tends to a limit;
this gives the extension over 0. Being injective, it is again a chart.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

open Filter Topology Set UpperHalfPlane CongruenceSubgroup MatrixGroups
open OAI.NumberTheory.Transcendence.Analytic

/-! ## Curve charts -/

variable {X : Type*} [TopologicalSpace X] [Plots X]

lemma chart_to_complex {x : X} (h : HasDim x 1) :
    ∃ e : Chart X ℂ, x ∈ e.source := by
  obtain ⟨e, he⟩ := h
  let l : Cn 1 ≃L[ℂ] ℂ := ContinuousLinearEquiv.funUnique _ _ _
  refine ⟨e.trans (Chart.ofCLE l), ?_⟩
  rw [RegChart.trans_source]
  exact ⟨he, trivial⟩

/-- A locally injective holomorphic map of curves is locally an isomorphism. -/
lemma chartAt_of_univalent_complex {z : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f z)
    {s : Set ℂ} (hs : s ∈ 𝓝 z) (hi : InjOn f s) :
    ChartAt f z := by
  let g := Function.invFunOn f s
  have left : LeftInvOn g f s := hi.leftInvOn_invFunOn
  have nonconst (w : ℂ) (hw : s ∈ 𝓝 w) :
      ¬ ∀ᶠ y in 𝓝 w, f y = f w := by
    intro h
    obtain ⟨y, ⟨hy,e⟩,ne⟩ := (((eventually_mem_set.mpr hw).and h).filter_mono
      (nhdsWithin_le_nhds (s := {w}ᶜ)) |>.and (eventually_mem_nhdsWithin)).exists
    exact ne (hi hy (mem_of_mem_nhds hw) e)
  have map (w : ℂ) (hw : s ∈ 𝓝 w) (ha : AnalyticAt ℂ f w) :
      map f (𝓝 w) = 𝓝 (f w) :=
    le_antisymm ha.continuousAt
      (ha.eventually_constant_or_nhds_le_map_nhds.resolve_left (nonconst w hw))
  have d : ∀ᶠ w in 𝓝[≠] z, deriv f w ≠ 0 := by
    refine hf.deriv.eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_
    intro h
    obtain ⟨u,hu,op,hz⟩ := mem_nhds_iff.mp (hf.eventually_analyticAt.and h)
    have ho := op.isOpen_inter_preimage_of_deriv_eq_zero
      (fun w hw => (hu hw).1.differentiableAt.differentiableWithinAt)
      (fun w hw => (hu hw).2) {f z}
    exact nonconst z hs ((ho.eventually_mem ⟨hz,rfl⟩).mono fun _ hw => hw.2)
  have rg : ∀ᶠ y in 𝓝 (f z), f (g y) = y := by
    rw [←map z hs hf, eventually_map]
    filter_upwards [hs] with w hw
    rw [left hw]
  have cg (w : ℂ) (hw : s ∈ 𝓝 w) (ha : AnalyticAt ℂ f w) : ContinuousAt g (f w) := by
    rw [ContinuousAt, ← map w hw ha, tendsto_map'_iff, left (mem_of_mem_nhds hw)]
    exact tendsto_id.congr' (by filter_upwards [hw] with y hy; exact (left hy).symm)
  have dg : ∀ᶠ y in 𝓝[≠] (f z), DifferentiableAt ℂ g y := by
    rw [eventually_nhdsWithin_iff]
    have eh := rg.eventually_nhds
    rw [←map z hs hf, eventually_map] at eh ⊢
    filter_upwards [eh, eventually_mem_nhds_iff.mpr hs, hf.eventually_analyticAt,
      eventually_nhdsWithin_iff.mp d] with w hw hu ha hn hne
    have hd := hn (show w ≠ z from ne_of_apply_ne f hne)
    refine (HasDerivAt.of_local_left_inverse (cg w hu ha) ?_ hd hw).differentiableAt
    rw [left (mem_of_mem_nhds hu)]
    exact ha.differentiableAt.hasDerivAt
  have ag := Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt dg
    (cg z hs hf)
  exact .of_inverse g (holAt_iff.mpr hf) (holAt_iff.mpr ag)
    (by filter_upwards [hs] with y hy; exact left hy) rg

lemma chartAt_of_univalent {z : ℂ} {f : ℂ → X}
    (hf : ContinuousAt f z)
    (ha : ∀ᶠ w in 𝓝[≠] z, HolAt f w)
    {s : Set ℂ} (hs : s ∈ 𝓝 z) (hi : InjOn f s) (hd : HasDim (f z) 1) :
    ChartAt f z := by
  obtain ⟨e, he⟩ := chart_to_complex hd
  have hem := hf.eventually (e.open_source.eventually_mem he)
  have ae : AnalyticAt ℂ (e ∘ f) z := by
    refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
      ((e.continuousAt he).comp hf)
    filter_upwards [ha, hem.filter_mono nhdsWithin_le_nhds] with w haw hew
    exact (holAt_iff.mp ((e.regAt hew).comp haw)).differentiableAt
  have u : s ∩ f ⁻¹' e.source ∈ 𝓝 z := inter_mem hs hem
  have c := chartAt_of_univalent_complex ae u
    (fun _ hx _ hy eq => hi hx.1 hy.1 (e.injOn hx.2 hy.2 eq))
  have d : ChartAt e.symm ((e ∘ f) z) := ⟨e.symm,e.map_source he,rfl⟩
  exact (d.comp c).congr <| hem.mono fun w hw => e.left_inv hw

variable {M : ℕ}
local notation "G" => SL(2, ℤ)
variable {H : Subgroup G}

/-- Traces of elements of absolute trace ≤2 are 2. -/
def IsNeat (H : Subgroup G) : Prop :=
  ∀ g ∈ H, -2 ≤ g.val.trace → g.val.trace ≤ 2 → g.val.trace = 2

lemma IsNeat.gamma1 (hM : 5 ≤ M) (le : H ≤ Gamma1 M) : IsNeat H := by
  intro g hg h₁ h₂
  have hd : (M : ℤ) ∣ 2 - g.val.trace := by
    obtain ⟨ha,hb,-⟩ := (Gamma1_mem M g).mp (le hg)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    simp [Matrix.trace_fin_two, ha, hb]
    ring
  by_contra hne
  have := Int.le_of_dvd (show 0 < 2 - g.val.trace by omega) hd
  omega

lemma IsNeat.gamma (hM : 3 ≤ M) (le : H ≤ Gamma M) : IsNeat H := by
  intro g hg h₁ h₂
  have hd : (M : ℤ) * M ∣ 2 - g.val.trace := by
    have := g.property
    rw [Matrix.det_fin_two] at this
    rw [Matrix.trace_fin_two, show 2 - _ = (g 0 0 - 1) * (g 1 1 - 1) - g 0 1 * g 1 0 by
      linear_combination -this]
    obtain ⟨ha,hb,hc,hd⟩ := Gamma_mem.mp (le hg)
    refine dvd_sub (mul_dvd_mul ?_ ?_) (mul_dvd_mul ?_ ?_)
    all_goals rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp [*]
  by_contra hne
  have := Int.le_of_dvd (show 0 < 2 - g.val.trace by omega) hd
  nlinarith

-- Adapted from Rankin.gamma1_free.
open ModularGroup Rankin in
lemma IsNeat.free (h : IsNeat H) {g : G} (hg : g ∈ H)
    {z : ℍ} (hz : g • z = z) : g = 1 := by
  let j := denom g z
  have ji : j.im = g 1 0 * z.im := by simp [j, denom_apply]
  have jr : j.re = g 1 0 * z.re + g 1 1 := by simp [j, denom_apply]
  have jn : Complex.normSq j = 1 := by
    have := ModularGroup.im_smul_eq_div_normSq g z
    rw [hz, eq_div_iff (Complex.normSq_pos.mpr (denom_ne_zero g z)).ne'] at this
    exact mul_left_cancel₀ z.im_ne_zero (this.trans (mul_one _).symm)
  let t := g 0 0 + g 1 1
  have hf := Rankin.sl_mul_denom g z
  rw [hz] at hf
  have ht : (t : ℝ) = 2*j.re := by
    have hi : z.re * j.im + z.im * j.re = g 0 0 * z.im := by
      simpa using congrArg Complex.im hf
    rw [ji,jr] at hi
    rw [jr, show t = g 0 0 + g 1 1 from rfl, Int.cast_add]
    apply mul_left_cancel₀ z.im_ne_zero
    linear_combination -hi
  rw [Complex.normSq_apply] at jn
  have ht2 : t = 2 := by
    have h1 : -2 ≤ t := by exact_mod_cast show (-2 : ℝ) ≤ t from by nlinarith only [jn,ht]
    have h2 : t ≤ 2 := by exact_mod_cast show (t : ℝ) ≤ 2 from by nlinarith only [jn,ht]
    simpa [Matrix.trace_fin_two] using h g hg
      (by simpa [Matrix.trace_fin_two] using h1) (by simpa [Matrix.trace_fin_two] using h2)
  rw [ht2, Int.cast_ofNat] at ht
  have hc' : j.im = 0 := by rw [show j.re = 1 by linarith] at jn; nlinarith
  have c : g 1 0 = 0 := by simpa [ji,z.im_ne_zero] using hc'
  rw [jr,c] at ht
  have d : g 1 1 = 1 := by
    exact_mod_cast show (g 1 1 : ℝ) = 1 from by push_cast at ht; linarith
  have a : g 0 0 = 1 := by unfold t at ht2; omega
  have b : g 0 1 = 0 := by simpa [denom_apply, c,d,a] using hf.symm
  ext i k
  fin_cases i <;> fin_cases k <;> assumption

def Fibers (H : Subgroup G) (f : ℍ → X) : Prop :=
  ∀ z w, f z = f w ↔ ∃ γ ∈ H, γ • z = w

open scoped Rankin in
lemma Fibers.chart {f : ℍ → X} (h : Fibers H f) (small : IsNeat H) (z : ℍ)
    (hf : HolAt f z) (hd : HasDim (f z) 1) : ChartAt f z := by
  obtain ⟨u, hu, free⟩ := ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self G z
  have inj : InjOn f u := by
    intro x hx y hy eq
    obtain ⟨γ,hγ,e⟩ := (h x y).mp eq
    have ne : γ = 1 := small.free hγ (free γ ⟨y, ⟨x,hx,e⟩,hy⟩)
    simpa [ne] using e
  have o := chart_ofComplex z.im_pos
  have af : HolAt (f ∘ ofComplex) (z : ℂ) := regAt_upper_domain.mp hf
  obtain ⟨d,hd',ed⟩ := o
  rw [←ed] at af
  have eq : d (z : ℂ) = z := by rw [ed, ofComplex_apply]
  have u' := inter_mem (d.open_source.mem_nhds hd')
    ((d.continuousAt hd') (show u ∈ 𝓝 (d (z : ℂ)) by rwa [eq]))
  have c := chartAt_of_univalent af.continuousAt
    (af.eventually.filter_mono nhdsWithin_le_nhds) u'
    (fun _ hx _ hy e => d.injOn hx.1 hy.1 (inj hx.2 hy.2 e)) (by simpa [eq] using hd)
  rw [ed] at c
  exact (c.comp (chart_upper_coe z)).congr <| .of_forall fun w => by simp

/-! ## Cusp width and horoballs -/

open ModularGroup

def stepGroup (H : Subgroup G) (γ : G) : AddSubgroup ℤ where
  carrier := {n | γ * T ^ n * γ⁻¹ ∈ H}
  zero_mem' := by simp only [mem_ofPred, zpow_zero, mul_one, mul_inv_cancel, Subgroup.one_mem]
  add_mem' := by
    intro i j hi hj
    simp only [mem_ofPred] at *
    rw [zpow_add, show γ * (T ^ i * T ^ j) * γ⁻¹ =
      γ * T ^ i * γ⁻¹ * (γ * T ^ j * γ⁻¹) by group]
    exact H.mul_mem hi hj
  neg_mem' := by
    intro i hi
    simp only [mem_ofPred] at *
    rw [zpow_neg, show γ * (T ^ i)⁻¹ * γ⁻¹ = (γ * T ^ i * γ⁻¹)⁻¹ by group]
    exact H.inv_mem hi

def width (H : Subgroup G) (γ : G) : ℕ :=
  addOrderOf ((1 : ℤ) : ℤ ⧸ stepGroup H γ)

lemma width_dvd_iff (H : Subgroup G) (γ : G) (n : ℤ) :
    (width H γ : ℤ) ∣ n ↔ γ * T ^ n * γ⁻¹ ∈ H := by
  rw [width, addOrderOf_dvd_iff_zsmul_eq_zero, ← QuotientAddGroup.mk_zsmul,
    QuotientAddGroup.eq_zero_iff, zsmul_eq_mul, mul_one, Int.cast_id]
  rfl

lemma width_one (M : ℕ) : width (Gamma1 M) 1 = 1 := by
  apply Nat.eq_one_of_dvd_one
  have : (width (Gamma1 M) 1 : ℤ) ∣ 1 := by
    rw [width_dvd_iff, zpow_one, one_mul, inv_one, mul_one]
    apply (Gamma1_mem M T).mpr
    change ((1 : ℤ) : ZMod M) = 1 ∧ ((1 : ℤ) : ZMod M) = 1 ∧ ((0 : ℤ) : ZMod M) = 0
    simp
  exact_mod_cast this

lemma width_dvd (M : ℕ) (le : Gamma M ≤ H) (γ : G) : width H γ ∣ M := by
  rw [← Int.natCast_dvd_natCast, width_dvd_iff]
  apply le
  exact (Gamma_normal M).conj_mem _ (by
    simpa using ModularGroup_T_pow_mem_Gamma M M dvd_rfl) γ

lemma width_mem (H : Subgroup G) (γ : G) : γ * T ^ width H γ * γ⁻¹ ∈ H := by
  rw [← zpow_natCast, ← width_dvd_iff]

lemma width_pos (H : Subgroup G) [H.FiniteIndex] (γ : G) : 0 < width H γ := by
  obtain ⟨n, hn, -, e⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.FiniteIndex.index_ne_zero (H := H)) (γ * T * γ⁻¹)
  refine Nat.pos_of_dvd_of_pos ?_ hn
  rw [← Int.natCast_dvd_natCast, width_dvd_iff, zpow_natCast]
  rwa [← conj_pow]

lemma width_Gamma (M : ℕ) (γ : G) : width (Gamma M) γ = M := by
  refine Nat.dvd_antisymm (width_dvd M le_rfl γ) ?_
  have h := (Gamma_normal M).conj_mem _ (width_mem (Gamma M) γ) γ⁻¹
  rw [inv_inv, mul_assoc γ, inv_mul_cancel_left, mul_assoc,
    inv_mul_cancel, mul_one, Gamma_mem, ← zpow_natCast, coe_T_zpow] at h
  rw [← ZMod.natCast_eq_zero_iff]
  simpa using h.2.1

lemma im_le_inv (z : ℍ) (g : G) (h : g 1 0 ≠ 0) : (g • z).im ≤ 1 / z.im := by
  rw [ModularGroup.im_smul_eq_div_normSq,
    div_le_div_iff₀ (normSq_denom_pos _ z.im_ne_zero) z.im_pos, one_mul]
  refine le_trans ?_ (c_mul_im_sq_le_normSq_denom _ _)
  have : 1 ≤ (g 1 0 : ℝ) ^ 2 := by
    exact_mod_cast Int.add_one_le_iff.mpr (sq_pos_of_ne_zero h)
  rw [mul_pow, ←pow_two]
  simpa using le_mul_of_one_le_left (sq_nonneg z.im) this

lemma im_le_max (z : ℍ) (g : G) : (g • z).im ≤ max z.im (1 / z.im) := by
  by_cases h : g 1 0 = 0
  · obtain ⟨n,e⟩ := exists_eq_T_zpow_of_c_eq_zero h
    rw [e, im_T_zpow_smul]
    exact le_max_left ..
  exact le_max_of_le_right (im_le_inv z g h)

lemma translate_high (small : IsNeat H) (γ g : G)
    (hg : γ * g * γ⁻¹ ∈ H) (z : ℍ)
    (hz : 1 < z.im) (hz' : 1 < (g • z).im) : ∃ n : ℤ, g = T ^ n := by
  have hc : g 1 0 = 0 := by
    by_contra h
    exact hz'.not_ge ((im_le_inv z g h).trans (div_le_one_of_le₀ hz.le z.im_pos.le))
  have had : g 0 0 * g 1 1 = 1 := by
    simpa only [Matrix.det_fin_two, hc, mul_zero, sub_zero] using g.property
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp had with ⟨ha,hd⟩ | ⟨ha,hd⟩
  · refine ⟨g 0 1, Subtype.ext ?_⟩
    rw [coe_T_zpow]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha,hd,hc]
  have tr (x y : G) : (x*y).val.trace = (y*x).val.trace := Matrix.trace_mul_comm ..
  have e : (γ*g*γ⁻¹).val.trace = g.val.trace := by rw [tr, inv_mul_cancel_left]
  rw [Matrix.trace_fin_two (A := g.val),ha,hd] at e
  have := small _ hg (by omega) (by omega)
  omega

/-! ## The punctured disk parameter -/

open Function

variable {n : ℕ} [NeZero n]

lemma param_eq {z w : ℂ} :
    Periodic.qParam n z = Periodic.qParam n w ↔ ∃ k : ℤ, z = w + k * n := by
  rw [Periodic.qParam, Periodic.qParam, Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun k => ?_
  push_cast
  have : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp

lemma q_fiber (z w : ℍ) : q n w = q n z ↔
    ∃ l : ℤ, (n : ℤ) ∣ l ∧ w = T ^ l • z := by
  rw [q,q,param_eq]
  constructor
  · rintro ⟨k,e⟩
    refine ⟨k*n,dvd_mul_left ..,?_⟩
    ext
    rw [coe_T_zpow_smul_eq, e]
    push_cast
    rfl
  · rintro ⟨_, ⟨k,rfl⟩, rfl⟩
    rw [coe_T_zpow_smul_eq]
    exact ⟨k, by push_cast; ring⟩

lemma chart_q (z : ℍ) : ChartAt (q n) z := by
  have c : ChartAt (Periodic.qParam n) (z : ℂ) := by
    refine chartAt_of_univalent_complex
      (Periodic.differentiable_qParam.analyticAt _)
      (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1/2)) ?_
    intro x hx y hy e
    obtain ⟨k,hk⟩ := param_eq.mp e
    have : dist x y < 1 := lt_of_le_of_lt (dist_triangle_right x y z)
      (by linarith [Metric.mem_ball.mp hx, Metric.mem_ball.mp hy])
    rw [dist_eq_norm, hk, add_sub_cancel_left, norm_mul, Complex.norm_intCast,
      Complex.norm_natCast] at this
    by_cases h : k = 0
    · simpa [h] using hk
    refine (this.not_ge (one_le_mul_of_one_le_of_one_le ?_ ?_)).elim
    · exact_mod_cast Int.add_one_le_iff.mpr (abs_pos.mpr h)
    · exact_mod_cast Nat.add_one_le_iff.mpr (NeZero.pos n)
  exact c.comp (chart_upper_coe z)

lemma map_q : map (q n) atImInfty = 𝓝[≠] 0 := by
  apply le_antisymm (tendsto_q n)
  intro s h
  exact transfer_disk (N := n) (f := 0) (P := fun x _ => x ∈ s) h

/-! ## Limits -/

omit [Plots X] in
lemma limit_of_finite_cluster [CompactSpace X] [T2Space X] (l : Filter X) [NeBot l]
    (h : ∀ u ∈ l, ∃ t ∈ l, IsPreconnected t ∧ t ⊆ u)
    {s : Set X} (hs : s.Finite) (hs' : ∀ x, ClusterPt x l → x ∈ s) :
    ∃ x ∈ s, l ≤ 𝓝 x := by
  obtain ⟨x,hx⟩ := exists_clusterPt_of_compactSpace l
  refine ⟨x,hs' x hx, fun u hu => ?_⟩
  have a : (s \ {x})ᶜ ∈ 𝓝 x := (hs.sdiff.isClosed.isOpen_compl).mem_nhds (by simp)
  obtain ⟨w, hw, closed, sub⟩ := exists_mem_nhds_isClosed_subset (inter_mem hu a)
  have hxw : x ∈ interior w := mem_interior_iff_mem_nhds.mpr hw
  have avoid : ∀ᶠ y in l, y ∉ w \ interior w := by
    rw [←not_frequently]
    intro freq
    obtain ⟨y,hy,cy⟩ :=
      (closed.sdiff isOpen_interior).isCompact.exists_clusterPt_of_frequently freq
    exact (sub hy.1).2 ⟨hs' y cy,fun e => hy.2 ((show y = x from e) ▸ hxw)⟩
  obtain ⟨t,ht,conn,sub'⟩ := h _ avoid
  have st : t ⊆ interior w :=
    conn.subset_of_closure_inter_subset isOpen_interior
      ((hx.frequently (isOpen_interior.eventually_mem hxw)).and_eventually
        (eventually_mem_set.mpr ht) |>.exists |>.imp (fun _ e => ⟨e.2,e.1⟩))
      (fun _ hy => by
        by_contra ne; exact sub' hy.2 ⟨closure_minimal interior_subset closed hy.1,ne⟩)
  exact mem_of_superset ht fun _ hy => (sub (interior_subset (st hy))).1

/-! ## Cusp disks -/

structure Uniform (H : Subgroup G) (u : ℍ → X) : Prop where
  small : IsNeat H
  dim : PureDim X 1
  chart : ∀ z, ChartAt u z
  fibers : Fibers H u
  finite : (closure (range u) \ range u).Finite

namespace Uniform
variable [CompactSpace X] [T2Space X] {u : ℍ → X} (h : Uniform H u)

include h
lemma limit (γ : G) :
    ∃ x ∉ range u, Tendsto (fun z => u (γ • z)) atImInfty (𝓝 x) := by
  let f := fun z => u (γ • z)
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun z =>
    ((h.chart _).comp (chart_smul_SL γ z)).continuousAt
  refine (limit_of_finite_cluster (map f atImInfty) ?_ h.finite ?_).imp (fun _ hx => ⟨hx.1.2,hx.2⟩)
  · intro s hs
    obtain ⟨a,ha⟩ := (atImInfty_mem _).mp (mem_map.mp hs)
    let t := {z : ℍ | max a 1 ≤ z.im}
    refine ⟨f '' t, image_mem_map ((atImInfty_mem _).mpr ⟨_,fun _ h => h⟩),
      IsPreconnected.image ?_ f cf.continuousOn,
      image_subset_iff.mpr fun _ hz => ha _ ((le_max_left ..).trans hz)⟩
    apply isEmbedding_coe.isInducing.isPreconnected_image.mp
    have eq : UpperHalfPlane.coe '' t = {z | max a 1 ≤ z.im} :=
      le_antisymm (image_subset_iff.mpr fun _ h => h)
        fun z hz => ⟨⟨z,(zero_lt_one.trans_le (le_max_right ..)).trans_le hz⟩,hz,rfl⟩
    exact eq.symm ▸ (convex_halfSpace_im_ge _).isPreconnected
  · intro x hx
    refine ⟨?_, ?_⟩
    · apply mem_closure_iff_nhds.mpr
      intro s hs
      obtain ⟨z,hz⟩ := (frequently_map.mp (hx.frequently (eventually_mem_set.mpr hs))).exists
      exact ⟨_,hz,_,rfl⟩
    rintro ⟨z,rfl⟩
    obtain ⟨b,hb⟩ := exists_gt (max z.im (1 / z.im))
    let t := {w : ℍ | max w.im (1 / w.im) < b}
    have ht : ∀ᶠ y in 𝓝 (u z), y ∈ u '' t := by
      rw [← (h.chart z).map_nhds]
      exact image_mem_map ((isOpen_lt (continuous_im.max
        (continuous_const.div continuous_im im_ne_zero)) continuous_const).mem_nhds hb)
    have high : ∀ᶠ w : ℍ in atImInfty, b ≤ w.im :=
      (atImInfty_mem _).mpr ⟨_, fun _ h => h⟩
    obtain ⟨w,⟨v,hv,e⟩,hw⟩ :=
      ((frequently_map.mp (hx.frequently ht)).and_eventually high).exists
    obtain ⟨g,-,eq⟩ := (h.fibers _ _).mp e
    have := im_le_max v (γ⁻¹ * g)
    rw [mul_smul, eq, inv_smul_smul] at this
    exact not_lt_of_ge (hw.trans this) hv

open Classical in
def disk (γ : G) (a : ℂ) : X :=
  if a = 0 then (h.limit γ).choose else
  u (γ • invFun (q (width H γ)) a)

lemma disk_zero_not (γ : G) : h.disk γ 0 ∉ range u := by
  rw [disk, ite_eq_left rfl]
  exact (h.limit γ).choose_spec.1

variable [H.FiniteIndex]

lemma disk_q (γ : G) (z : ℍ) : h.disk γ (q (width H γ) z) = u (γ • z) := by
  have : NeZero (width H γ) := ⟨(width_pos H γ).ne'⟩
  rw [disk, ite_eq_right (q_ne _ _)]
  symm
  obtain ⟨l,d,e⟩ := (q_fiber z _).mp (invFun_eq (f := q (width H γ)) ⟨z,rfl⟩)
  rw [h.fibers]
  exact ⟨_, (width_dvd_iff H γ l).mp d, by rw [e, mul_smul, inv_smul_smul, mul_smul]⟩

omit [H.FiniteIndex] in
lemma tendsto_disk_zero (γ : G) :
    Tendsto (fun z => u (γ • z)) atImInfty (𝓝 (h.disk γ 0)) := by
  rw [disk, ite_eq_left rfl]
  exact (h.limit γ).choose_spec.2

lemma continuousAt_disk_zero (γ : G) : ContinuousAt (h.disk γ) 0 := by
  have : NeZero (width H γ) := ⟨(width_pos H γ).ne'⟩
  rw [← continuousWithinAt_compl_self, ContinuousWithinAt, ← map_q (n := width H γ),
    tendsto_map'_iff, show h.disk γ ∘ q (width H γ) = _ from funext (h.disk_q γ)]
  exact h.tendsto_disk_zero γ

lemma disk_inj (γ : G) :
    InjOn (h.disk γ) (insert 0 (q (width H γ) '' {z | 1 < z.im})) := by
  have : NeZero (width H γ) := ⟨(width_pos H γ).ne'⟩
  rintro a (rfl|⟨z,hz,rfl⟩) b (rfl|⟨w,hw,rfl⟩) e
  · rfl
  · rw [h.disk_q] at e
    exact (h.disk_zero_not _ ⟨_,e.symm⟩).elim
  · rw [h.disk_q] at e
    exact (h.disk_zero_not _ ⟨_,e⟩).elim
  · rw [h.disk_q,h.disk_q,h.fibers] at e
    obtain ⟨g,hg,eq⟩ := e
    let g' := γ⁻¹ * g * γ
    have ge : g' • z = w := by rw [mul_smul,mul_smul,eq,inv_smul_smul]
    have gm : γ * g' * γ⁻¹ ∈ H := by
      rwa [show γ * g' * γ⁻¹ = g by dsimp only [g']; group]
    obtain ⟨l,el⟩ := translate_high h.small γ g' gm z hz (ge.symm ▸ hw)
    rw [el] at ge gm
    exact ((q_fiber z w).mpr ⟨l,(width_dvd_iff H γ l).mpr gm,ge.symm⟩).symm

lemma chart_disk (γ : G) : ChartAt (h.disk γ) 0 := by
  have : NeZero (width H γ) := ⟨(width_pos H γ).ne'⟩
  refine chartAt_of_univalent (h.continuousAt_disk_zero γ) ?_ ?_
    (h.disk_inj γ) (h.dim _)
  · rw [← map_q (n := width H γ), eventually_map]
    refine .of_forall fun z => (chart_q z).regAt_comp_iff.mp ?_
    rw [show h.disk γ ∘ q (width H γ) = _ from funext (h.disk_q γ)]
    exact ((h.chart _).comp (chart_smul_SL γ z)).regAt
  · rw [insert_mem_nhds_iff, ← map_q (n := width H γ)]
    exact image_mem_map ((atImInfty_mem _).mpr ⟨2,fun _ hz => lt_of_lt_of_le (by norm_num) hz⟩)

omit [H.FiniteIndex] in
private lemma cusp_of_fd (γ : G) (x : X) (hx : x ∉ range u)
    (hcl : x ∈ closure ((fun z => u (γ • z)) '' fd)) :
    x = h.disk γ 0 := by
  let f := fun z => u (γ • z)
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun z =>
    ((h.chart _).comp (chart_smul_SL γ z)).continuousAt
  by_contra ne
  obtain ⟨v,vm,vc,vs⟩ := exists_mem_nhds_isClosed_subset
    ((isOpen_ne_fun continuous_id continuous_const).mem_nhds (Ne.symm ne))
  obtain ⟨a,ha⟩ := (atImInfty_mem _).mp (h.tendsto_disk_zero γ vm)
  have sub : closure (f '' fd) ⊆ v ∪ f '' truncatedFundamentalDomain a := by
    refine closure_minimal ?_
      (vc.union ((isCompact_truncatedFundamentalDomain a).image cf).isClosed)
    rintro _ ⟨z,hz,rfl⟩
    rcases le_total a z.im with high | low
    · exact Or.inl (ha _ high)
    · exact Or.inr ⟨z,⟨hz,low⟩,rfl⟩
  rcases sub hcl with xv | ⟨z,-,e⟩
  · exact vs xv rfl
  · exact hx ⟨_,e⟩

lemma cusps : closure (range u) \ range u = range (fun γ => h.disk γ 0) := by
  apply le_antisymm
  · intro x hx
    let f (r : G ⧸ H) := (fun z => u (r.out⁻¹ • z)) '' fd
    have cover : range u ⊆ ⋃ r, f r := by
      rintro _ ⟨z,rfl⟩
      obtain ⟨g,hg⟩ := exists_smul_mem_fd z
      let r : G ⧸ H := g
      refine mem_iUnion.mpr ⟨r,_,hg,?_⟩
      symm
      exact (h.fibers _ _).mpr
        ⟨r.out⁻¹ * g, QuotientGroup.eq.mp (Quotient.out_eq r), mul_smul ..⟩
    have cl := closure_mono cover hx.1
    rw [closure_iUnion_of_finite] at cl
    obtain ⟨r,hr⟩ := mem_iUnion.mp cl
    exact ⟨_,(h.cusp_of_fd _ x hx.2 hr).symm⟩
  · rintro _ ⟨γ,rfl⟩
    refine ⟨?_,h.disk_zero_not γ⟩
    exact isClosed_closure.mem_of_tendsto (h.tendsto_disk_zero γ)
      (.of_forall fun _ => subset_closure (mem_range_self _))

lemma cusps' (dense : DenseRange u) : (range u)ᶜ = range (fun γ => h.disk γ 0) := by
  simp [← h.cusps, dense.closure_range, Set.sdiff_eq]

/-- Continuous extension of a diamond map compatible with uniformization. -/
lemma extend (dense : DenseRange u) (g : G) (compat : ∀ z w, u z = u w → u (g • z) = u (g • w)) :
    ∃ a : X → X, Continuous a ∧ ∀ z, a (u z) = u (g • z) := by
  have ex (x : X) : ∃ y, (∀ z, u z = x → y = u (g • z)) ∧
      (x ∉ range u → ∃ γ, x = h.disk γ 0 ∧ y = h.disk (g * γ) 0) := by
    by_cases hx : x ∈ range u
    · obtain ⟨z,rfl⟩ := hx
      exact ⟨_, fun w hw => compat z w hw.symm, fun h => (h ⟨z,rfl⟩).elim⟩
    · obtain ⟨γ,e⟩ := show x ∈ range (fun γ => h.disk γ 0) by rwa [← h.cusps' dense]
      exact ⟨_, fun z hz => (hx ⟨z,hz⟩).elim, fun _ => ⟨γ,e.symm,rfl⟩⟩
  choose a ai ab using ex
  have au (z : ℍ) : a (u z) = u (g • z) := ai _ _ rfl
  refine ⟨a,continuous_iff_continuousAt.mpr (fun x => ?_), au⟩
  by_cases hx : x ∈ range u
  · obtain ⟨z,rfl⟩ := hx
    rw [ContinuousAt, ← (h.chart z).map_nhds, tendsto_map'_iff, au,
      show a ∘ u = _ from funext au]
    exact ((h.chart _).comp (chart_smul_SL g z)).continuousAt
  · obtain ⟨γ,rfl,e⟩ := ab x hx
    have : NeZero (width H γ) := ⟨(width_pos H γ).ne'⟩
    rw [ContinuousAt, ← (h.chart_disk γ).map_nhds, tendsto_map'_iff]
    change ContinuousAt (a ∘ h.disk γ) 0
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt,
      ← map_q (n := width H γ), tendsto_map'_iff, comp_apply, e]
    exact (h.tendsto_disk_zero (g * γ)).congr
      (fun z => by simp only [mul_smul, comp_apply, h.disk_q, au])

end Uniform

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
