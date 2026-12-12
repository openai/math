module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.ROrbit

/-!
# The limiting normalized orbit and leading determinant

Completes the ray estimates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec

open Set Filter Topology Matrix

attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Matrix.Norms.Operator ComplexOrder
open ODE

variable {r n : Type} [Fintype r] [DecidableEq n] [Fintype n]
    {B : Pairing n}

/-- Positive flags converge, in projector coordinates, to a positive flag. -/
structure FlagLimit (B : Pairing n) (F : ℝ → Filtration n) (f : Filtration n) : Prop where
  pos : ∀ᶠ t in atTop, B.Positive (F t)
  positive : B.Positive f
  proj (p : ℤ) : Tendsto (fun t => B.P (F t) p) atTop (𝓝 (B.P f p))

namespace FlagLimit

open H VHS

variable {F G : ℝ → Filtration n} {f g : Filtration n}

lemma of_proj (hp : ∀ᶠ t in atTop, B.Positive (F t))
    (h : ∀ p, ∃ x, Tendsto (fun t => B.P (F t) p) atTop (𝓝 x)) :
    ∃ f, FlagLimit B F f := by
  choose x hx using h
  let L : Mat n ≃ₗ[ℂ] Op (n → ℂ) := Matrix.toLin'.trans LinearMap.toContinuousLinearMap
  have e {f} (hf : B.Positive f) p : L (B.P f p) = hf.flag.P p :=
    ContinuousLinearMap.ext (hf.P_mulVec p)
  have hl : Tendsto (fun t p => L (B.P (F t) p)) atTop (𝓝 (fun p => L (x p))) :=
    tendsto_pi_nhds.mpr fun p => (L.continuous_of_finiteDimensional.tendsto _).comp (hx p)
  obtain ⟨⟨f, hf⟩, he⟩ := (Flag.closed_range_P (M := B.model)).mem_of_tendsto hl
    (hp.mono fun _ ht => ⟨ht.flag, (funext (e ht)).symm⟩)
  refine ⟨f, hp, hf, fun p => ?_⟩
  rw [L.injective ((e hf p).trans (congrFun he p))]
  exact hx p

lemma of_metric (hp : ∀ᶠ t in atTop, B.Positive (F t))
    {x} (hh : Growth 0 (fun t => B.H (F t)) x)
    (ht : ∀ p ∈ B.steps, Tidy (fun t => B.gr (F t) p)) :
    ∃ f, FlagLimit B F f := by
  have det : ‖x.det‖ = ‖B.Q.det‖ :=
    tendsto_nhds_unique (lim_det hh.lim).norm (tendsto_const_nhds.congr'
      (hp.mono fun _ hi => hi.H_det.symm))
  have pd : x.PosDef := by
    refine (hh.psd (hp.mono fun _ hi => hi.posDef.posSemidef)).posDef_iff_isUnit.mpr ?_
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ←norm_ne_zero_iff, det, norm_ne_zero_iff]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp B.isUnit).ne_zero
  have conv (p) (h : p ∈ B.steps) : ∃ v, Growth 0 (fun t => B.gr (F t) p) v := by
    rcases (ht p h).dichotomy 0 with he | ⟨d, hd, v, hv, hg⟩
    · exact he
    have hz : vᴴ * x * v = 0 :=
      ((hg.adj.mul hh).mul hg).unique
        (((hh.mul hg).weaken (by linarith)).congr (by
          filter_upwards [hp] with t hi
          rw [hi.H_gr, mul_assoc, (hi.proj_gr p).idem]))
    exact (hv (trace_energy pd (by rw [hz, trace_zero]))).elim
  choose! v hv using conv
  refine of_proj hp fun p => ⟨∑ q ∈ B.steps, if p ≤ q then v q else 0, ?_⟩
  have hl : Tendsto (fun t => ∑ q ∈ B.steps, if p ≤ q then B.gr (F t) q else 0)
      atTop (𝓝 (∑ q ∈ B.steps, if p ≤ q then v q else 0)) :=
    tendsto_finsetSum _ fun q hq => by
      by_cases h:p≤q
      · simpa [h] using! (hv q hq).lim
      · simp [h]
  exact hl.congr' (hp.mono fun _ hi => (hi.P_sum p).symm)

lemma maps (hf : FlagLimit B F f) (hg : FlagLimit B G g) {X : Mat n} {p q}
    (he : ∀ᶠ t in atTop, ∀ v ∈ F t p, X *ᵥ v ∈ G t q) (v) (hv : v ∈ f p) :
    X *ᵥ v ∈ g q := by
  have hl := lim_mulVec (tendsto_const_nhds (x := X)) (lim_mulVec (hf.proj p)
    (tendsto_const_nhds (x := v)))
  rw [(hf.positive.proj p).fix _ hv] at hl
  exact (hg.positive.proj q).mem_iff.mpr (tendsto_nhds_unique
    (lim_mulVec (hg.proj q) hl)
    (hl.congr' (by
      filter_upwards [he, hf.pos, hg.pos] with t ht hi hj
      exact ((hj.proj q).fix _ (ht _ ((hi.proj p).mem v))).symm)))

lemma transport (hf : FlagLimit B F f) (hg : FlagLimit B G g) {X : Mat n}
    (hu : IsUnit X) (he : ∀ᶠ t in atTop, push X (F t) = G t) :
    push X f = g := by
  ext p v
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hf.maps hg (X := X) (he.mono fun t ht _ h => by
      rw [←ht]; exact mulVec_mem_push _ h) w hw
  · exact fun hv => (mem_push_iff hu).mpr (hg.maps hf
      (he.mono fun t ht _ h => (mem_push_iff hu).mp (by rwa [ht])) v hv)

end FlagLimit

namespace Orbit

variable {N : r → Mat n} {f : Fr n} {c : ℝ} (h : Orbit B N f c)

/-- Dilation data. -/
structure Zoom (B : Pairing n) (N : r → Mat n) where
  J : SplitMW (∑ i, N i)
  skew : B.Skew J.Y
  comm (i : r) : ⁅J.Y, N i⁆ = (-2:ℂ) • N i

variable (Z : Zoom B N)

namespace Zoom

def scaleMat := Z.J.dilation (1/2)

/-- Transported frame at t*u on the zoomed scale. -/
def point (Z : Zoom B N) (h : Orbit B N f c) (u : r → ℝ) (t : ℝ) :=
  (h.ray u t).act (Z.scaleMat t)

variable {t : ℝ}

lemma iso (ht : 0 < t) : B.Isom (Z.scaleMat t) := by
  rw [scaleMat, Z.J.dilation_eq ht]
  exact (Z.skew.real _).exp

lemma scale_tidy : Tidy Z.scaleMat :=
  ((Tidy.const _).mul (scale.tidy _ _)).mul (.const _)

lemma inv_scale_tidy : Tidy (fun t => (Z.scaleMat t)⁻¹) := by
  have hg : Tidy (Z.J.dilation (-(1/2))) :=
    ((Tidy.const _).mul (scale.tidy _ _)).mul (.const _)
  exact hg.congr (by
    filter_upwards [eventually_gt_atTop 0] with t ht using (Z.J.inv_dilation ht _).symm)

lemma scale_N (ht : 0 < t) (i) :
    Z.scaleMat t * N i * (Z.scaleMat t)⁻¹ = (t:ℂ)⁻¹ • N i :=
  Z.J.dilation_contract ht _ (Z.comm i)

lemma valid (ht : 0 < t) (u) : (Z.point h u t).Valid :=
  (h.val u t).act (Z.iso ht).isUnit

lemma low (ht : 0 < t) (u) (i) : Lowers (N i) (Z.point h u t).fil := by
  have hu := (Z.iso ht).isUnit
  have e : N i * Z.scaleMat t = (t:ℂ) • (Z.scaleMat t * N i) := by
    apply (mat_inv_unit hu).mul_right_cancel
    rw [mul_assoc, mat_mul_inv hu, mul_one, smul_mul_assoc, Z.scale_N ht,
      smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr ht.ne')]
  rw [point, Fr.fil_act]
  rintro p _ ⟨v, hv, rfl⟩
  rw [mulVecLin_apply, mulVec_mulVec, e, smul_mulVec, ←mulVec_mulVec]
  exact Submodule.smul_mem _ _ (mulVec_mem_push _ (h.low u t i p v hv))

lemma add_point (ht : 0 < t) (u v) :
    Z.point h (u+v) t = (Z.point h u t).atY N v := by
  have hu := (Z.iso ht).isUnit
  have lin_eq : Z.scaleMat t * lin N v * (Z.scaleMat t)⁻¹ = (t:ℂ)⁻¹ • lin N v := by
    simp only [lin, pencil, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [mul_smul_comm, smul_mul_assoc, Z.scale_N ht, smul_comm]
  have e : Z.scaleMat t * Spec.shift N (imVec (t • v)) = Spec.shift N (imVec v) * Z.scaleMat t := by
    apply (mat_inv_unit hu).mul_right_cancel
    rw [mul_assoc (Spec.shift _ _), mat_mul_inv hu, mul_one, Spec.shift, Spec.shift, ←Matrix.exp_conj _ _ hu,
      pencil_imVec, pencil_imVec, lin_smul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      lin_eq, smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr ht.ne')]
  rw [point, point, ray, smul_add, ←h.toLogs.atY_atY, Fr.atY, Fr.act_act, e, ←Fr.act_act]
  rfl

variable {u : r → ℝ} (hu : ∀ i, 0 < u i)
include hu

lemma positive : ∀ᶠ t in atTop, B.Positive (Z.point h u t).fil := by
  filter_upwards [eventually_gt_atTop 0, h.positive hu] with t ht hp
  rw [point, Fr.fil_act]
  exact hp.push (Z.iso ht)

lemma den : ∀ᶠ t in atTop, (Z.point h u t).den B = h.D u t := by
  filter_upwards [eventually_gt_atTop 0, h.positive hu] with t ht hp
  exact (h.val u t).den_isom hp (Z.iso ht)

lemma gr_tidy (p : ℤ) (hp : p ∈ B.steps) :
    Tidy (fun t => B.gr (Z.point h u t).fil p) := by
  have hg : Tidy (fun t => B.gr (h.ray u t).fil p) := by
    refine ((h.tidyD u).inv.smul (.poly (((h.poly u).pNum B p).sub
      ((h.poly u).pNum B (p+1))))).congr ?_
    filter_upwards [h.positive hu, h.nonzero hu] with t hf hn
    rw [(h.val u t).pNum_sub hf hp]
    exact inv_smul_smul₀ hn _
  refine ((Z.scale_tidy.mul hg).mul Z.inv_scale_tidy).congr ?_
  filter_upwards [eventually_gt_atTop 0, h.positive hu] with t ht hf
  rw [point, Fr.fil_act, ←hf.gr_push (Z.iso ht), mul_assoc, mat_mul_inv (Z.iso ht).isUnit, mul_one]

lemma flag [DecidableEq r] (hc : RayControl) :
    ∃ g, FlagLimit B (fun t => (Z.point h u t).fil) g := by
  obtain ⟨x, hx⟩ := h.normalized hc hu Z.J
  refine FlagLimit.of_metric (Z.positive h hu) (hx.congr ?_) (Z.gr_tidy h hu)
  filter_upwards [eventually_gt_atTop 0, h.positive hu] with t ht hp
  have hv := (Z.iso ht).isUnit
  rw [point, Fr.fil_act, H, ←hp.H_push (Z.iso ht), ←Z.J.inv_dilation ht, ←scaleMat]
  simp [conjTranspose_nonsing_inv, mul_assoc, cancel hv, cancel (adj_unit hv)]

end Zoom

variable [DecidableEq r] (hc : RayControl)
include hc

lemma resolved {g : Fr n} (hg : g.Valid)
    (hl : FlagLimit B (fun t => (Z.point h 1 t).fil) g.fil) :
    Orbit B N (g.atY N (-1)) 0 where
  toLogs := h.toLogs
  valid := hg.atY ..
  pos u hu := by
    obtain ⟨G, hG⟩ := Z.flag h hu hc
    rw [h.toLogs.atY_atY, Fr.fil_atY, hl.transport hG (shift_unit _ _) ?_]
    · exact hG.positive
    · filter_upwards [eventually_gt_atTop 0] with t ht
      rw [←Fr.fil_atY, ←Z.add_point h ht, add_neg_cancel_left]
  lowers i := by
    rw [Fr.fil_atY]
    refine Lowers.push_of_commute ?_ (h.toLogs.comm_shift i _)
    exact fun p => hl.maps hl ((eventually_gt_atTop (0:ℝ)).mono fun _ ht => Z.low h ht 1 i p)

variable {u : r → ℝ}

omit hc [DecidableEq r] in
lemma proportional {g : Fr n} (hg : g.Valid)
    (hl : FlagLimit B (fun t => (Z.point h 1 t).fil) g.fil)
    {d : ℝ} {k : ℂ} (hd : Growth d (h.D 1) (k * g.den B))
    (hu : ∀ i, 0 < u i) :
    Growth d (h.D u) (k * ((g.atY N (-1)).atY N u).den B) := by
  let M := Spec.shift N (imVec (-1 + u))
  let E := B.Q⁻¹ * (Mᴴ * B.Q * M - B.Q)
  have e : Mᴴ * B.Q * M = B.Q + B.Q * E := by
    rw [show E = _ from rfl, ←mul_assoc, mat_mul_inv B.isUnit, one_mul]
    abel
  let ratio (f : Fr n) := ∏ p ∈ Fr.steps B, (1 + B.P f.fil p * E).det
  have hr : Growth 0 (fun t => ratio (Z.point h 1 t)) (ratio g) :=
    Growth.at_zero.mpr (tendsto_finsetProd _ fun p _ =>
      lim_det (tendsto_const_nhds.add ((hl.proj p).mul_const _)))
  rw [h.toLogs.atY_atY, Fr.atY, hg.den_act hl.positive e, ←mul_assoc]
  have := hd.mul hr
  rw [add_zero] at this
  apply this.congr
  have hone : ∀ i, 0 < (1:r → ℝ) i := fun _ => zero_lt_one
  filter_upwards [hl.pos, eventually_gt_atTop 0, Z.den h hone, Z.den h hu] with t hp ht hd hd'
  rw [←hd, ←hd']
  change _ * ∏ p ∈ _, _ = _
  rw [←(Z.valid h ht 1).den_act hp e]
  rw [←Fr.atY, ←Z.add_point h ht, add_neg_cancel_left]

include h in
theorem bounds : RayBounds B N f := by
  obtain ⟨J, hs, hcomm⟩ := h.splitting hc
  let zoom : Zoom B N := ⟨J, hs, hcomm⟩
  have hu : ∀ i, 0 < (1:r → ℝ) i := fun _ => zero_lt_one
  obtain ⟨F, hl⟩ := zoom.flag h hu hc
  have hp : ProjectsFil (B.P F) F := hl.positive.proj
  let g := Fr.mk (B.P F) 1
  have hg : g.Valid := hp.valid
  have hlim : FlagLimit B (fun t => (zoom.point h 1 t).fil) g.fil := by
    rwa [show g.fil = F from hp.fil]
  have hn := hg.den_ne_zero hlim.positive
  obtain ⟨x, hx, hd⟩ := h.det_limit hc hu
  exact h.bounds_of_limit hc ⟨_, _, h.resolved zoom hc hg hlim, div_ne_zero hx hn,
    fun _ => h.proportional zoom hg hlim (by rwa [div_mul_cancel₀ _ hn])⟩

end Orbit

theorem RayTheorem.assemblyStep (hc : RayControl) : RayTheorem where
  bounds h := h.bounds hc

end OAI.NumberTheory.Transcendence.MumfordTate.Spec
