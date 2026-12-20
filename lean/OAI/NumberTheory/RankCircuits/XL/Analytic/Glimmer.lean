module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Thread
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Refine

/-!
# Horizontal roots have no parabolic monodromy

At any cusp we can compare to a meromorphic function of the level,
by horizontality, so the quotient tends to a nonzero constant.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart

open Auto
open Nat (Primes)
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve

open UpperHalfPlane Filter Topology
open scoped Manifold LaurentSeries

variable {n N : ℕ}

open Complex

lemma tendsto_of_pow_tail (hn : n ≠ 0) {g : ℂ → ℂ}
    (ha : ∀ᶠ z in comap Complex.im atTop, AnalyticAt ℂ g z)
    {c : ℂ} (hc : c ≠ 0) (h : Tendsto (g ^ n) (comap Complex.im atTop) (𝓝 c)) :
    ∃ d : ℂ, d ≠ 0 ∧ Tendsto g (comap Complex.im atTop) (𝓝 d) := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.pos_of_ne_zero hn)
  let a := fun z => g z ^ n / c
  have hl : Tendsto a (comap Complex.im atTop) (𝓝 1) :=
    div_self hc ▸ h.div_const c
  obtain ⟨t,ht,e⟩ := mem_comap.mp
    (ha.and (hl.eventually (Complex.isOpen_slitPlane.mem_nhds one_mem_slitPlane)))
  obtain ⟨b,hb⟩ := mem_atTop_sets.mp ht
  let s := {z : ℂ | b < z.im}
  have os : IsOpen s := isOpen_lt continuous_const continuous_im
  have bs {z} (hz : z ∈ s) : AnalyticAt ℂ g z ∧ a z ∈ slitPlane := e (hb _ hz.le)
  let f := fun z => r * exp (log (a z) / n)
  have tf : Tendsto f (comap Complex.im atTop) (𝓝 r) := by
    simpa using tendsto_const_nhds (x := r) |>.mul
      ((hl.clog one_mem_slitPlane).div_const (n : ℂ)).cexp
  have ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have af : AnalyticOnNhd ℂ f s := by
    intro z hz
    have aa : AnalyticAt ℂ a z := ((bs hz).1.pow n).div analyticAt_const hc
    exact analyticAt_const.mul (((aa.clog (bs hz).2).div analyticAt_const ne).cexp)
  have ef : Set.EqOn (g^n) (f^n) s := by
    intro z hz
    dsimp [f]
    rw [mul_pow,hr,← exp_nat_mul,mul_div_cancel₀ _ ne,exp_log (slitPlane_ne_zero (bs hz).2)]
    exact (mul_div_cancel₀ _ hc).symm
  obtain ⟨d,hd,ed⟩ := root_scale hn os (convex_halfSpace_im_gt b).isPreconnected
    (fun _ hz => (bs hz).1) af ef
  refine ⟨d*r, fun eh => hc ?_, (tf.const_mul d).congr' ?_⟩
  · rw [← one_mul c,← hd,← hr,← mul_pow,eh,zero_pow hn]
  · exact ed.symm.eventuallyEq_of_mem (mem_comap.mpr ⟨_,Ioi_mem_atTop b,Set.Subset.rfl⟩)

open OAI.NumberTheory.Transcendence.Exponential.ME.Modular (anOn)

lemma tendsto_of_pow (hn : n ≠ 0) {F G : ℍ → ℂ} (hf : MDiff F) (hg : MDiff G)
    {c : ℂ} (hc : c ≠ 0) (h : Tendsto ((F/G)^n) atImInfty (𝓝 c)) :
    ∃ d : ℂ, d ≠ 0 ∧ Tendsto (F/G) atImInfty (𝓝 d) := by
  have ne : ∀ᶠ τ in atImInfty, G τ ≠ 0 := by
    filter_upwards [h.eventually_ne hc] with τ hτ gτ
    exact hτ (by rw [Pi.pow_apply,Pi.div_apply,gτ,div_zero,zero_pow hn])
  have ha : ∀ᶠ z in comap Complex.im atTop, AnalyticAt ℂ ((F/G) ∘ ofComplex) z := by
    filter_upwards [tendsto_comap_im_ofComplex.eventually ne,
      tendsto_comap.eventually (eventually_gt_atTop (0 : ℝ))] with z hz zi
    exact (anOn hf z zi).div (anOn hg z zi) hz
  obtain ⟨d,hd,t⟩ := tendsto_of_pow_tail hn ha hc (h.comp tendsto_comap_im_ofComplex)
  exact ⟨d,hd,(t.comp tendsto_coe_atImInfty).congr (by simp [Function.comp_def])⟩

variable [NeZero N]

lemma Reads.unit_limit {x s} (h : Reads N x s) {F : ℍ → ℂ} (hF : HasExpansion N F s)
    (hx : far x = 1) :
    ∃ c : ℂ, c ≠ 0 ∧ Tendsto F atImInfty (𝓝 c) := by
  have xn : x ≠ 0 := by rintro rfl; rw [map_zero] at hx; exact zero_ne_one hx
  rw [h.far_eq xn, ← zpow_zero (notch N),
    (zpow_right_strictMono₀ (notch_gt N)).injective.eq_iff, neg_eq_zero] at hx
  have o : s.orderTop = 0 := by rw [← HahnSeries.order_eq_orderTop_of_ne_zero (h.ne.mpr xn),hx]; rfl
  obtain ⟨c,hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hF.atZero.meromorphicAt
    (by rw [← hF.atZero.orderTop,o])
  have t := hF.tendsto_iff.mpr hc
  exact ⟨c, by rintro rfl; exact (hF.zero_iff.mp t).ne' o,t⟩

section Rooted

/-- A holomorphic root of a light horizontal class. -/
structure Rooted (N n : ℕ) (x : X) (F : ℍ → ℂ) : Prop where
  ne : n ≠ 0
  horiz : Horiz (full N) n x
  light : Light x
  holo : MDiff F
  root : F^n = face x

variable {x : X} {F : ℍ → ℂ}

namespace Rooted

omit [NeZero N] in
lemma make (hn : n ≠ 0) (hx : Horiz (full N) n x) (hl : Light x) :
    ∃ F, Rooted N n x F := by
  obtain ⟨F,hF,e⟩ := light_root hn hx hl
  exact ⟨F,hn,hx,hl,hF,e⟩

lemma weak (h : Rooted N n x F) : Weak N 0 (F^n) :=
  h.root.symm ▸ h.light.weak h.horiz.mem

omit [NeZero N] in
lemma nonzero (h : Rooted N n x F) : F ≠ 0 := by
  rintro rfl
  exact h.light.face_ne h.horiz.ne (by rw [← h.root,zero_pow h.ne])

lemma dance (h : Rooted N n x F) {g} (hg : g ∈ GammaQ N) :
    ∃ c : ℂ, c^n = 1 ∧ ∀ τ, F (g • τ) = c * F τ := by
  obtain ⟨c,hc,e⟩ := proportional h.ne (h.holo.comp (mdiff_QG_smul g)) h.holo
    (funext (weak_fixed h.weak hg))
  exact ⟨c,hc,congrFun e⟩

variable [Weighted]

lemma upper (h : Rooted N n x F) {g} (hg : g ∈ GammaQ N) (hu : g.m.c = 0) (τ : ℍ) :
    F (g • τ) = F τ := by
  obtain ⟨y,my,e⟩ := h.horiz.unit far far_place
  rw [← fiber_top] at my
  obtain ⟨a,ma,b,mb,la,lb,_,rfl⟩ := fiber_light my
  rw [fiber_top] at ma mb
  rw [div_pow, div_div_eq_mul_div] at e
  have wa := la.weak ma
  have wb := lb.weak mb
  obtain ⟨c,hc,t⟩ := (((h.light.read h.horiz.mem).mul ((lb.read mb).pow n)).div
    ((la.read ma).pow n)).unit_limit
      (((h.light.weak h.horiz.mem).has.mul (wb.has.pow n)).div (wa.has.pow n)) e
  rw [← h.root,← mul_pow,← div_pow] at t
  obtain ⟨d,hd,t⟩ := tendsto_of_pow h.ne (h.holo.mul wb.holo) wa.holo hc t
  obtain ⟨z,_,hz⟩ := h.dance hg
  have e : z * d = d := tendsto_nhds_unique (t.const_mul z)
    ((t.comp (tendsto_QG_smul hu)).congr (fun s => by
      rw [Function.comp_apply,Pi.div_apply,Pi.mul_apply,Pi.div_apply,Pi.mul_apply,
        weak_fixed wa hg,weak_fixed wb hg,hz,mul_assoc,mul_div_assoc]))
  have : z = 1 := mul_right_cancel₀ hd (by rw [e,one_mul])
  rw [hz,this,one_mul]

end Rooted

lemma horiz_rotate (h : Horiz (full N) n x) (γ : SG) :
    Horiz (full N) n (sgAct γ x) where
  mem := sgAct_full h.mem γ
  ne := (map_ne_zero _).mpr h.ne
  unit w hw := by
    obtain ⟨y,my,e⟩ := h.unit _ (turn_place hw γ)
    exact ⟨_,sgAct_full my γ, by rwa [← map_pow,← map_div₀]⟩

lemma Rooted.rotate (h : Rooted N n x F) (γ : SG) :
    Rooted N n (sgAct γ x) (fun τ => F ((sgQ γ)⁻¹ • τ)) where
  ne := h.ne
  horiz := horiz_rotate h.horiz γ
  light := h.light.rat _
  holo := h.holo.comp (mdiff_QG_smul _)
  root := by rw [sgAct,h.light.face_rat,← h.root]; rfl

open scoped OnePoint

lemma Rooted.parabolic [Weighted] (h : Rooted N n x F) {g} (hg : g ∈ GammaQ N)
    {z : Auto.P} (he : g • z = z) (τ : ℍ) :
    F (g • τ) = F τ := by
  obtain ⟨γ,rfl⟩ := exists_sgQ_infty z
  have hg' := GammaQ.conj_sgQ γ⁻¹ hg
  rw [map_inv,inv_inv] at hg'
  have hu : ((sgQ γ)⁻¹ * g * sgQ γ) • (∞ : Auto.P) = ∞ := by
    rw [mul_smul,mul_smul,he,inv_smul_smul]
  rw [QG.smul_infty_eq] at hu
  simpa only [map_inv,inv_inv,mul_smul,smul_inv_smul] using
    (h.rotate γ⁻¹).upper hg' hu ((sgQ γ)⁻¹ • τ)

end Rooted

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
