module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.UnramifiedCovers
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetric
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Convex.Contractible
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.PlaneMetric
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Axes

/-!
# Metric descent

For either kind of model, deck transformations are isometries;
in the flat case they're translations.
Descend the gown: define the stretch of a tile as the speed of
any local lift.
Identify the dual distance with the quotient distance by testing on
distance-to-fiber.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open Topology Filter Metric Set
open scoped UpperHalfPlane

namespace QuotientMetricDescent
attribute [local instance] connected proper

variable [Hull]

public theorem entireAffine (f : ℂ ≃ₜ ℂ) (h : Hol f) (z : ℂ) :
    f z = z * deriv f 0 + f 0 := by
  have df : Differentiable ℂ f :=
    fun z => (holAt_iff_analyticAt.mp (h z)).differentiableAt
  have hn : deriv f 0 ≠ 0 :=
    Hull.deriv_ne (p := f) (c := Tile.refl) (d := Tile.refl) (z := 0)
      (h _) (mem_univ _) (mem_univ _) ⟨_, univ_mem, f.injective.injOn⟩
  let g w := (dslope f 0 w)⁻¹
  have dd {F : ℂ → ℂ} (hF : Differentiable ℂ F) : Differentiable ℂ (dslope F 0) :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr hF.differentiableOn)
  have dg : Differentiable ℂ g := by
    refine (dd df).inv ?_
    intro w
    rcases eq_or_ne w 0 with rfl|hw
    · simpa
    rw [dslope_of_ne _ hw, slope_def_field, sub_zero]
    exact div_ne_zero (sub_ne_zero.mpr (f.injective.ne hw)) hw
  have e : dslope g 0 z = 0 := by
    apply (dd dg).apply_eq_of_tendsto_cocompact
    have i : Tendsto (fun w : ℂ => w⁻¹) (cocompact ℂ) (𝓝 0) := by
      rw [← cobounded_eq_cocompact]
      exact tendsto_inv₀_cobounded
    have i' : Tendsto (fun w => (f w - f 0)⁻¹) (cocompact ℂ) (𝓝 0) :=
      i.comp (show Tendsto _ _ _ from (f.trans (Homeomorph.subRight (f 0))).map_cocompact.le)
    have t := i'.sub (i.const_mul (g 0))
    rw [mul_zero, sub_zero] at t
    refine t.congr' ?_
    have n : ∀ᶠ w in cocompact ℂ, w ≠ 0 := isCompact_singleton.compl_mem_cocompact
    filter_upwards [n] with w hw
    rw [dslope_of_ne _ hw, slope_def_field, sub_zero, sub_div, div_eq_mul_inv (g 0)]
    congr 1
    unfold g
    rw [dslope_of_ne _ hw, slope_def_field, sub_zero, inv_div]
    field_simp
  have hz : g z = g 0 :=
    sub_eq_zero.mp (by rw [← sub_smul_dslope, e, smul_zero])
  have ez : dslope f 0 z = deriv f 0 := by simpa [g] using hz
  rw [← sub_eq_iff_eq_add, ← sub_smul_dslope, ez, sub_zero, smul_eq_mul]

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]

public theorem deck_flat {p : ℂ → S} (hp : Model .flat p) (γ : deck p) (z : ℂ) :
    γ.val z = z + γ.val 0 := by
  have e := entireAffine γ.val (Hull.deck_hol hp.hol hp.cover γ)
  by_cases h : deriv γ.val 0 = 1
  · rw [e z, h, mul_one]
  replace h := sub_ne_zero.mpr (Ne.symm h)
  have : γ = 1 := Hull.deck_ext (Hull.model_reg hp)
    (x := γ.val 0 / (1 - deriv γ.val 0)) (by
      change γ.val (_ / _) = γ.val 0 / _
      rw [e (_ / _)]
      field_simp
      ring)
  subst γ
  exact (add_zero z).symm

variable {k : Kind} {p : k.Plane → S}

theorem deck_iso (hp : Model k p) (γ : deck p) : Isometry γ.val := by
  cases k with
  | flat =>
    change ℂ → S at p
    change deck p at γ
    change Isometry (γ.val : ℂ → ℂ)
    refine Isometry.of_dist_eq fun x y => ?_
    rw [deck_flat hp γ x, deck_flat hp γ y, dist_add_right]
  | hyp =>
    have a := Hull.deck_hol hp.hol hp.cover
    refine Isometry.of_dist_eq fun x y => le_antisymm (Axis.nonexp (a γ) x y) ?_
    exact (congrArg₂ dist (γ.val.left_inv x) (γ.val.left_inv y)).ge.trans
      (Axis.nonexp (a γ⁻¹) _ _)

variable {g : ConformalMetric S} {h : ConformalMetric k.Plane}

omit [Hull] [IsSurface S] in
theorem pull (hg : Fits k p g) (hh : Fits k id h) : h.Pull g p :=
  fun c d _ hc hd => (stretch hh c hc).trans (hg c d hc hd)

lemma liftTile (hp : Model k p) (c : Tile S) {z : ℂ} (hz : z ∈ c.source) :
    ∃ d : Tile k.Plane, z ∈ d.source ∧ p ∘ d =ᶠ[𝓝 z] c := by
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp (c.open_source.mem_nhds hz)
  have hz' := mem_ball_self (x := z) hr
  let := (convex_ball z r).contractibleSpace ⟨z, hz'⟩
  obtain ⟨t, ht⟩ := hp.surj (c z)
  obtain ⟨d, hd, -, he⟩ := Hull.lift_tile hp.hol (c.sub _ isOpen_ball hrs)
    (fun x _ => hp.cover x)
    (inferInstanceAs (SimplyConnectedSpace (ball z r))) hz' ht
  exact ⟨d, hd.symm ▸ hz', he.eventuallyEq_of_mem (ball_mem_nhds z hr)⟩

lemma liftSpeed (hp : Model k p) (hh : Fits k id h)
    {a b : ℂ → k.Plane} {z} (ha : HolAt a z) (hb : HolAt b z)
    (he : p ∘ a =ᶠ[𝓝 z] p ∘ b) : h.speed a z = h.speed b z := by
  obtain ⟨γ, hγ⟩ := (Hull.model_reg hp).transitive (x := a z) he.self_of_nhds
  have hγ' := Hull.deck_hol hp.hol hp.cover γ
  rw [(isom_pull hh hγ' (deck_iso hp γ)).speed hγ' ha]
  apply h.speed_congr
  obtain ⟨u, ou, bu, inj⟩ := hp.cover.isLocalHomeomorph.isLocallyInjective (b z)
  filter_upwards [((hγ' _).comp _ ha).continuousAt.eventually
      (ou.eventually_mem (show γ.val (a z) ∈ u by rw [hγ]; exact bu)),
    hb.continuousAt.eventually (ou.eventually_mem bu), he] with w h₁ h₂ h₃
  exact inj h₁ h₂ ((deck_act γ _).trans h₃)

-- Compare the speed of any disk to the stretch in a lifted tile.
-- Cf. Stroke.speed_eq and pullback.
lemma liftRate (hp : Model k p) (hh : Fits k id h)
    {a : ℂ → k.Plane} {b : ℂ → S} {z}
    (ha : HolAt a z) (hb : HolAt b z) (eb : p ∘ a =ᶠ[𝓝 z] b)
    (c : Tile S) (hz : b z ∈ c.target) (d : Tile k.Plane)
    (hd : c.symm (b z) ∈ d.source) (ed : p ∘ d =ᶠ[𝓝 (c.symm (b z))] c) :
    h.speed a z = h.stretch d (c.symm (b z)) * ‖deriv (c.symm ∘ b) z‖ := by
  have u := (c.hol_symm hz).comp z hb
  have v : HolAt d ((c.symm ∘ b) z) := d.hol hd
  rw [liftSpeed hp hh ha (v.comp z u),
    h.speed_comp v (holAt_iff_analyticAt.mp u).differentiableAt,
    Function.comp_apply, h.speed_stretch d hd]
  exact eb.trans ((ed.comp_tendsto u.continuousAt).trans
    (hb.continuousAt.eventually (c.eventually_right_inverse hz))).symm

theorem gown (hp : Model k p) : ∃ g, Fits k p g := by
  obtain ⟨h, hh⟩ := exists_gown k
  have ex (c : Tile S) (z : ℂ) : ∃ r : ℝ, z ∈ c.source →
      ∀ d : Tile k.Plane, z ∈ d.source → p ∘ d =ᶠ[𝓝 z] c → r = h.stretch d z := by
    by_cases hz : z ∈ c.source
    · obtain ⟨d, hd, ed⟩ := liftTile hp c hz
      refine ⟨h.speed d z, fun _ a ha ea => ?_⟩
      rw [liftSpeed hp hh (d.hol hd) (a.hol ha) (ed.trans ea.symm), h.speed_stretch a ha]
    · exact ⟨0, fun h => (hz h).elim⟩
  choose r er using ex
  refine ⟨⟨r, ?_, ?_, ?_⟩, ?_⟩
  · intro c z hz
    obtain ⟨d, hd, ed⟩ := liftTile hp c hz
    refine ((h.smooth d |>.contDiffAt (d.open_source.mem_nhds hd)).congr_of_eventuallyEq
      ?_).contDiffWithinAt
    filter_upwards [c.open_source.eventually_mem hz, d.open_source.eventually_mem hd,
      eventually_eventually_nhds.mpr ed] with w hc hd' ed'
    exact er c w hc d hd' ed'
  · intro c z hz
    obtain ⟨d, hd, ed⟩ := liftTile hp c hz
    rw [er c z hz d hd ed]
    exact h.pos d hd
  · intro b c z hb hz
    obtain ⟨a, ha, ea⟩ := liftTile hp b hb
    obtain ⟨d, hd, ed⟩ := liftTile hp c (c.map_target hz)
    rw [er b z hb a ha ea, er c _ (c.map_target hz) d hd ed, ← h.speed_stretch a ha]
    exact liftRate hp hh (a.hol ha) (b.hol hb) ea c hz d hd ed
  · intro a c z ha hz
    change rate a z = r c _ * _
    obtain ⟨d, hd, ed⟩ := liftTile hp c (c.map_target hz)
    rw [← speed hh (a.hol ha), er c _ (c.map_target hz) d hd ed]
    exact liftRate hp hh (a.hol ha) ((hp.hol _).comp _ (a.hol ha))
      .rfl c hz d hd ed

theorem fits_comp {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
    {q : k.Plane → T} {g' : ConformalMetric T} {f : S → T}
    (hp : Model k p) (hg : Fits k p g) (hg' : Fits k q g') (hf : Hol f) (he : f ∘ p = q) :
    g.Pull g' f := by
  subst q
  obtain ⟨h, hh⟩ := exists_gown k
  refine (ConformalMetric.pull_iff hf).mpr fun c z hc => ?_
  obtain ⟨d, hd, ed⟩ := liftTile hp c hc
  rw [← g.speed_stretch c hc, ← g.speed_congr ed, ← g'.speed_congr (ed.fun_comp f),
    ← (pull hg hh).speed hp.hol (d.hol hd)]
  exact (pull hg' hh).speed (hf.comp hp.hol) (d.hol hd)

theorem mile (hp : Model k p) (hg : Fits k p g) : SurfaceLength p g := by
  have : ConnectedSpace S := hp.surj.connectedSpace hp.cover.continuous
  obtain ⟨h, hh⟩ := exists_gown k
  have reg := Hull.model_reg hp
  have H := pull hg hh
  have LH := hp.cover.isLocalHomeomorph
  have d_le (x y) : g.d (p x) (p y) ≤ dist x y := by
    rw [← ENNReal.ofReal_le_ofReal_iff dist_nonneg, ← d_eq hh, g.ofReal_d, h.ofReal_d]
    exact H.ed_le hp.hol x y
  have lift (x : k.Plane) (y : S) : ∃ w, p w = y ∧ g.d (p x) y = dist x w := by
    let s := p ⁻¹' {y}
    have close : IsClosed s := isClosed_singleton.preimage hp.cover.continuous
    have ex := close.exists_infDist_eq_dist (hp.surj y)
    have fiber {u v} (e : p u = p v) : infDist u s ≤ infDist v s := by
      obtain ⟨γ, hγ⟩ := reg.transitive e.symm
      obtain ⟨w, hw, ew⟩ := ex v
      rw [ew, ← (deck_iso hp γ).dist_eq, hγ]
      exact infDist_le_dist_of_mem (show p (γ.val w) = y by rw [deck_act γ]; exact hw)
    choose σ eσ using hp.surj
    let f (z : S) := infDist (σ z) s
    have fe (u) : f (p u) = infDist u s :=
      (fiber (eσ _)).antisymm (fiber (eσ _).symm)
    have lip (z) : g.LipAt f z 1 := by
      obtain ⟨v, rfl⟩ := hp.surj z
      rw [← ConformalMetric.tension_id, ← ConformalMetric.tension_pre_iff (LH.map_nhds_eq v), Function.id_comp,
        H.tension hp.hol LH, ← pitch_iff hh]
      refine Tilt.of_le (.of_forall fun a => ?_) (fun _ => dist_nonneg)
      simp only [Function.comp_apply, fe]
      simpa using (lipschitz_infDist_pt s).dist_le_mul a.1 a.2
    obtain ⟨w, hw, he⟩ := ex x
    change p w = y at hw
    refine ⟨w, hw, ?_⟩
    rw [← hw]
    refine (d_le x w).antisymm ?_
    have m := ConformalMetric.dist_le lip (p x) (p w)
    rw [one_mul, fe, he, fe, infDist_zero_of_mem (show w ∈ s from hw), Real.dist_0_eq_abs,
      abs_of_nonneg dist_nonneg] at m
    exact m
  refine ⟨d_le, ?_, lift, ?_, ?_⟩
  · intro x
    obtain ⟨u, ou, xu, inj⟩ := LH.isLocallyInjective x
    obtain ⟨r, hr, hru⟩ := Metric.mem_nhds_iff.mp (ou.mem_nhds xu)
    have ev := ball_mem_nhds x (show 0 < r / 3 by positivity)
    filter_upwards [prod_mem_nhds ev ev] with z hz
    obtain ⟨w, hw, ew⟩ := lift z.1 (p z.2)
    change dist z.1 x < _ ∧ dist z.2 x < _ at hz
    have wu : dist w x < r := by
      have d := dist_triangle w z.1 x
      rw [dist_comm w z.1, ← ew] at d
      linarith only [hz, d, d_le z.1 z.2, dist_triangle_right z.1 z.2 x]
    have zu : dist z.2 x < r := by linarith only [hz, hr]
    rw [ew, inj (hru wu) (hru zu) hw]
  · intro x y
    obtain ⟨w, hw, ew⟩ := lift x (p y)
    obtain ⟨γ, rfl⟩ := reg.transitive hw.symm
    exact ⟨γ, ew⟩
  · intro x R
    obtain ⟨z, rfl⟩ := hp.surj x
    have e : {y | g.d y (p z) ≤ R} = p '' closedBall z R := by
      refine Subset.antisymm ?_ (image_subset_iff.mpr fun y hy => (d_le y z).trans hy)
      intro y hy
      obtain ⟨w, hw, ew⟩ := lift z y
      refine ⟨w, ?_, hw⟩
      rw [mem_closedBall, dist_comm, ← ew, g.d_comm]
      exact hy
    rw [e]
    exact (isCompact_closedBall z R).image hp.cover.continuous

end QuotientMetricDescent

public theorem Keel.of_prerequisites [Hull] : Keel where
  proper := QuotientMetricDescent.proper
  axial x y := by
    obtain ⟨g, gx, gy⟩ := Axis.axialUp x y
    exact ⟨g, gx, by rw [gy, Axis.coe_up]⟩
  line := QuotientMetricDescent.line
  plane_gown := QuotientMetricDescent.exists_gown
  stretch h c _ hz := QuotientMetricDescent.stretch h c hz
  d_eq := QuotientMetricDescent.d_eq
  isom_pull := QuotientMetricDescent.isom_pull
  pull := QuotientMetricDescent.pull
  deck_iso := QuotientMetricDescent.deck_iso
  gown := QuotientMetricDescent.gown
  mile := QuotientMetricDescent.mile
  fits_comp := QuotientMetricDescent.fits_comp

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
