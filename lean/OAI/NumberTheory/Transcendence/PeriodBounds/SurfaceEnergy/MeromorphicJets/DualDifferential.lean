module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.PrincipalParts
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.LaurentSeries

/-!
# The differential produced by a ∂̄ obstruction
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Filter Metric
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

open LaurentSeries HahnSeries
open scoped PowerSeries
namespace Line

variable [IsSurface S] {L M : Line S} {f g h s t e : S → ℂ} {x : S} {z : ℂ}
variable {a : S → ℂ} {c : Tile S}

lemma cf_mul_low {i j : ℤ} (hh : Coord h x) (he : L.Frame e x)
    (hf : (bare S).Low f x i) (hs : L.Low s x j) :
    cf h x e (i+j) (f * s) = cf h x 1 i f * cf h x e j s := by
  rw [cf_eq,ls_mul hh he hf.mero hs.mero]
  exact (hf.order hh bare_frame).coeff_mul_add (hs.order hh he)

lemma first (hh : Coord h x) (hg : HolAt g x) :
    cf h x 1 1 g = dh g x / dh h x := by
  simpa [hh.deriv_eq hg] using ((bare_reg.mpr hg).cf_nat hh bare_frame 1)

lemma simple_change (hh : Coord h x) (he : L.Frame e x)
    (hg : Coord g x) (ha : L.Frame a x) :
    cf h x e (-1) (polarMono g a x 0) * (dh h x / e x)⁻¹ = a x / dh g x := by
  have hl : L.Low (polarMono g a x 0) x (-1) := (step_polar hg ha 0).low
  have hc : delta g x * polarMono g a x 0 =ᶠ[𝓝[≠] x] a := by
    filter_upwards [hg.dz] with _ hn
    exact show _ * (_ / delta g x _ ^ 1) = _ from by rw [pow_one,mul_div_cancel₀ _ hn]
  have h := cf_mul_low hh he (delta_step hg).low hl
  rw [add_neg_cancel,cf_congr hh hc,ha.1.value hh he,first hh hg.center.1,dh_delta] at h
  have hn := hh.dh_ne
  have hn' := he.2
  have hn'' := hg.dh_ne
  field_simp at h ⊢
  linear_combination -h

lemma hol_zpow (hf : HolAt f x) (hn : f x ≠ 0) (i : ℤ) : HolAt (f ^ i) x :=
  (chart x).read.mpr (((chart x).read.mp hf).zpow (by simpa [(chart x).zero]))

lemma regular_polar (he : L.Regular e x) (hh : HolAt h x) {y : S} (hn : h x ≠ h y) (l : ℕ) :
    L.Regular (polarMono h e y l) x := by
  rw [polar_eq]
  exact he.mul (hol_zpow (hh.sub hol_const) (sub_ne_zero.mpr hn) _)

variable [CompactSpace S]

lemma Test.hasSum {p : (S → ℂ) →ₗ[ℂ] ℂ} (hp : L.Test p) {ι : Type*}
    {g : ι → S → ℂ} {u : ι → ℝ} (hu : Summable u) (hb : ∀ i y, L.dye.size (g i) y ≤ u i)
    (h : ∀ y, HasSum (fun i => g i y) (a y)) :
    HasSum (fun i => p (g i)) (p a) := by
  have norm (z : ℂ) (y) : ‖z * (L.dye.wt y : ℂ)‖ = ‖z‖ * L.dye.wt y := by
    rw [norm_mul, Complex.norm_real,Real.norm_of_nonneg (L.dye.pos y).le]
  have ht := tendstoUniformly_tsum (f := fun i y => g i y * L.dye.wt y) hu
    (fun i y => by rw [norm]; exact hb i y)
  rw [HasSum,Metric.tendsto_nhds]
  intro ε he
  filter_upwards [Metric.tendstoUniformly_iff.mp ht _ (half_pos he)] with d hd
  rw [dist_comm,dist_eq_norm, ← map_sum, ← map_sub]
  refine (hp.bound (half_pos he).le (fun y => ?_)).trans_lt (half_lt_self he)
  simpa only [tsum_mul_right, (h y).tsum_eq, dist_eq_norm, ← Finset.sum_mul,
    ← sub_mul,norm,Weight.size,Pi.sub_apply,Finset.sum_apply] using (hd y).le

namespace Bell

variable (b : L.Bell)

lemma zero_of_safe (hs : L.Safe s x) : b.atPt x s = 0 := by
  obtain ⟨_,h,h'⟩ := hs.extend
  exact (b.punct_eq h').trans (b.zero_of_regular h)

lemma simple (hh : Coord h x) (he : L.Frame e x) (hs : L.Low s x (-1)) :
    b.atPt x s = cf h x e (-1) s * b.atPt x (polarMono h e x 0) := by
  rw [← smul_eq_mul, ← map_smul, ← sub_eq_zero, ← map_sub]
  apply b.zero_of_safe
  have hv : L.Low (polarMono h e x 0) x (-1) := (step_polar hh he 0).low
  exact ((hs.sub (hv.smul _)).succ_iff hh he).mpr (by simp [cf_polar hh he])

def tau (b : L.Bell) : S → ℂ := fun x =>
  dh (ch x) x / L.basis x x * b.atPt x (polarMono (ch x) (L.basis x) x 0)

lemma tau_eq (hh : Coord h x) (he : L.Frame e x) :
    (b.tau / (dh h / e)) x = b.atPt x (polarMono h e x 0) := by
  have c := chart x
  rw [Pi.div_apply, Pi.div_apply,tau,
    b.simple c (L.here x) (show L.Low (polarMono h e x 0) x (-1) from (step_polar hh he 0).low)]
  have heq := simple_change c (L.here x) hh he
  rw [← div_eq_mul_inv,div_eq_iff (div_ne_zero c.dh_ne (L.nz _))] at heq
  rw [heq,div_div_eq_mul_div]
  ring

lemma via_cut {U : Set S} {r : S → ℂ} (hr : Cut U r) (ho : r =ᶠ[𝓝 x] 1)
    (hf : ∀ y ∈ U, y ≠ x → L.Regular f y) :
    b.atPt x f = b.test (barr r * f) :=
  b.single_eq (sings_cut hr ho hf).here (sings_cut hr ho hf).away

end Bell

omit [CompactSpace S] in
/-- Where a cut can give a ∂̄ correction. -/
lemma barr_carrier {U : Set S} {r : S → ℂ} (hr : Cut U r) :
    tsupport (barr r) ⊆ U :=
  fun _ hx => by
    by_contra hn
    exact notMem_tsupport_iff_eventuallyEq.mpr
      (barr_ev_zero (hol_congr hol_const (hr.off hn).symm)) hx

omit [CompactSpace S] in
lemma barr_out {r : S → ℂ} (ho : r =ᶠ[𝓝 x] 1) :
    x ∉ tsupport (barr r) :=
  notMem_tsupport_iff_eventuallyEq.mpr (barr_ev_zero (hol_congr hol_const ho.symm))

lemma carrier_bound {U : Set S} {r : S → ℂ} (hr : Cut U r) (he : ∀ y ∈ U, L.Frame e y) :
    ∃ C > (0 : ℝ), ∀ y, L.dye.size (barr r * e) y ≤ C := by
  have hc : ContinuousOn (L.dye.size (barr r * e)) (tsupport (barr r)) := by
    intro y hy
    rw [show L.dye.size (barr r * e) = (K S).ink.size (barr r) * L.ink.size e from
      funext (dye_mul L _ _)]
    exact ((barr_size_cont (Eventually.of_forall hr.soft)).mul
      (he y (barr_carrier hr hy)).ink_cont).continuousWithinAt
  obtain ⟨C,hC⟩ := ((isClosed_tsupport _).isCompact.image_of_continuousOn hc).bddAbove
  refine ⟨max 1 C, by positivity, fun y => ?_⟩
  by_cases hy : barr r y = 0
  · rw [L.dye.size_zero (by simp [hy])]; positivity
  · exact le_max_of_le_right (hC ⟨y,subset_closure hy,rfl⟩)

/-- Bound ∂̄ correction by scalar multiplier. -/
lemma carrier_size {r : S → ℂ} {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hc : L.dye.size (barr r * e) x ≤ C)
    (h : barr r x ≠ 0 → ∃ z : ℂ, ‖z‖ ≤ D ∧ s x = e x * z) :
    L.dye.size (barr r * s) x ≤ C * D := by
  by_cases hx : barr r x = 0
  · rw [L.dye.size_zero (by simp [hx])]; positivity
  obtain ⟨z,hz,he⟩ := h hx
  apply le_trans _ (mul_le_mul hc hz (norm_nonneg _) hC)
  simp only [Weight.size,Pi.mul_apply,he,norm_mul]
  exact le_of_eq (by ring)

lemma carrier_polar {r : S → ℂ} {C D : ℝ} {y : S} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hc : L.dye.size (barr r * e) x ≤ C)
    (hd : barr r x ≠ 0 → ‖delta h y x‖⁻¹ ≤ D) (l : ℕ) :
    L.dye.size (barr r * polarMono h e y l) x ≤ C * D^(l+1) :=
  carrier_size hC (by positivity) hc fun hx =>
    ⟨_,by rw [norm_inv,norm_pow, ← inv_pow]; exact pow_le_pow_left₀ (by positivity) (hd hx) _,
     div_eq_mul_inv (e x) ((delta h y x)^(l+1))⟩

namespace Bell

variable (b : L.Bell)

/-- Geometric expansion of the moving simple-pole obstruction. -/
lemma expand (hh : Coord h x) (he : L.Frame e x) :
    ∀ᶠ y in 𝓝 x, HasSum (fun l => b.atPt x (polarMono h e x l) * delta h x y ^ l)
      ((b.tau / (dh h / e)) y) := by
  obtain ⟨V,hV,hj⟩ := hh.2
  obtain ⟨U,hs,ho,hx⟩ := mem_nhds_iff.mp (inter_mem hV (hh.eventually.and he.eventually))
  obtain ⟨r,hr,h1⟩ := cutoff isClosed_singleton ho (singleton_subset_iff.mpr hx)
  have hr1 : r =ᶠ[𝓝 x] 1 := h1 x rfl
  have hn {y z} (hy : y ∈ U) (hz : z ∈ U) (hne : z ≠ y) : h z ≠ h y :=
    fun eq => hne (hj (hs hz).1 (hs hy).1 eq)
  obtain ⟨C,hC,hb⟩ := carrier_bound hr (fun _ hz => (hs hz).2.2)
  have hn' {z} (hz : z ∈ tsupport (barr r)) : delta h x z ≠ 0 :=
    sub_ne_zero.mpr (hn hx (barr_carrier hr hz) (ne_of_mem_of_not_mem hz (barr_out hr1)))
  obtain ⟨D,hD,hb'⟩ : ∃ D > (0 : ℝ), ∀ z, barr r z ≠ 0 → ‖delta h x z‖⁻¹ ≤ D := by
    have hdc : ContinuousOn (fun z => ‖delta h x z‖⁻¹) (tsupport (barr r)) :=
      fun z hz => ((((hs (barr_carrier hr hz)).2.1.1.continuousAt.sub continuousAt_const).norm).inv₀
        (norm_ne_zero_iff.mpr (hn' hz))).continuousWithinAt
    obtain ⟨D,hD⟩ := ((isClosed_tsupport _).isCompact.image_of_continuousOn hdc).bddAbove
    exact ⟨max 1 D,by positivity,fun z hz => le_max_of_le_right (hD ⟨z,subset_closure hz,rfl⟩)⟩
  have cut {y} (hy : y ∈ U) (h1 : r =ᶠ[𝓝 y] 1) (l : ℕ) :
      b.atPt y (polarMono h e y l) = b.test (barr r * polarMono h e y l) :=
    b.via_cut hr h1 (fun _ hz he =>
      regular_polar (hs hz).2.2.1 (hs hz).2.1.1 (hn hy hz he) _)
  have small : ∀ᶠ y in 𝓝 x, ‖delta h x y‖ * D < 1 :=
    (hh.toward.norm.mul_const D).eventually (gt_mem_nhds (by simp))
  filter_upwards [ho.eventually_mem hx,hr1.eventuallyEq_nhds,small] with y hy hry hy'
  rw [b.tau_eq (hs hy).2.1 (hs hy).2.2, cut hy hry]
  simp_rw [cut hx hr1, mul_comm _ (delta h x y ^ _), ← smul_eq_mul, ← map_smul]
  refine b.spec.hasSum ((summable_geometric_of_lt_one (by positivity) hy').mul_left (C*D)) ?_ ?_
  · intro l z
    rw [show (delta h x y ^ l) • _ = (fun _ => delta h x y ^ l) * _ from rfl,
      Weight.size_mul, norm_pow]
    refine (mul_le_mul_of_nonneg_left (carrier_polar hC.le hD.le (hb z) (hb' z) _) (by positivity)).trans ?_
    rw [mul_pow,pow_succ]; exact le_of_eq (by ring)
  · intro z
    by_cases hz : barr r z = 0
    · simp [hz]
    have hzx := hn' (subset_closure hz)
    have hz' : ‖delta h x y / delta h x z‖ < 1 := by
      rw [norm_div,div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_left (hb' z hz) (norm_nonneg _)).trans_lt hy'
    convert! (hasSum_geometric_of_norm_lt_one hz').mul_right (barr r z * (e z / delta h x z)) using 1
    · ext l
      simp only [Pi.smul_apply, Pi.mul_apply, polarMono, smul_eq_mul, div_pow, pow_succ, delta, div_mul_eq_div_div]
      ring
    · simp only [smul_eq_mul, Pi.mul_apply, polarMono,zero_add,pow_one]
      rw [one_sub_div hzx, show delta h x z - delta h x y = h z - h y from sub_sub_sub_cancel_right ..,
        inv_div]
      field_simp

lemma expand_zoom (hh : Coord h x) (he : L.Frame e x) :
    ∀ᶠ z in 𝓝 0, HasSum (fun l => b.atPt x (polarMono h e x l) * (z-0)^l)
      (((b.tau / (dh h / e)) ∘ zoom h x) z) := by
  filter_upwards [hh.across.eventually (b.expand hh he),hh.left] with z hz hl
  simpa only [Function.comp_apply,hl, sub_zero] using hz

lemma tau_reg (d : L.Dual M) (x : S) : M.Regular b.tau x :=
  (read_reg (chart x) (d _ _ _ (L.here x) (chart x))).mpr
    (analyticAt_of_eventually_hasSum (b.expand_zoom (chart x) (L.here x)))

lemma polar (hh : Coord h x) (he : L.Frame e x) (l : ℕ) :
    b.atPt x (polarMono h e x l) = cf h x (dh h / e) l b.tau := by
  rw [(b.tau_reg L.duality x).cf_nat hh (he.dual hh),
    coeff_taylorSeries_of_eventually_hasSum (b.expand_zoom hh he)]

end Bell

/-- Residue in a specified coordinate. -/
def res (h : S → ℂ) (x : S) : (S → ℂ) →ₗ[ℂ] ℂ :=
  cf h x (dh h) (-1)

section
omit [CompactSpace S]

lemma Low.res (hs : (K S).Safe s x) (hh : Coord h x) : res h x s = 0 :=
  hs.zero hh (frame_dh hh) (by decide)

lemma Dual.res_polar (d : L.Dual M) (hh : Coord h x) (he : L.Frame e x)
    (ht : M.Mero t x) (l : ℕ) :
    res h x (polarMono h e x l * t) = cf h x (dh h / e) l t := by
  rw [res,cf_eq,ls_pair d hh he (step_polar hh he l).mero ht,ls_polar hh he,
    coeff_single_mul,one_mul, show (-1:ℤ) - (-l-1) = l by omega,cf_eq]

lemma Dual.res_safe (d : L.Dual M) (hh : Coord h x)
    (hs : L.Safe s x) (ht : M.Safe t x) : res h x (s * t) = 0 :=
  ((d.mix x).low hs ht).res hh

end

lemma Bell.residue (b : L.Bell) (hh : Coord h x) (hs : L.Mero s x) :
    b.atPt x s = res h x (s * b.tau) := by
  have hb := b.tau_reg L.duality x
  refine mero_induction hh (L.here x)
    (P := fun s => b.atPt x s = res h x (s * b.tau)) ?_ ?_ _ hs
  · intro u hu
    rw [b.zero_of_safe hu,L.duality.res_safe hh hu hb.safe]
  · intro u _ ih l a
    rw [map_add, map_smul, ih, add_mul, smul_mul_assoc, map_add, map_smul,
      L.duality.res_polar hh (L.here x) hb.mero, b.polar hh (L.here x)]

end Line

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
