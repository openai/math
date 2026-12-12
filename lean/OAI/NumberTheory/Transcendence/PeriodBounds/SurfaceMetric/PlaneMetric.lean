module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetric
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.LipschitzDistance
import Mathlib.Analysis.InnerProductSpace.Calculus
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Axes

/-!
# Conformal metric on the model plane

In plane coordinates the given distance is Euclidean distance times
a continuous factor, `factor` on diagonal. Thus the length slope on a
holomorphic disk can be computed either by differentiating in plane
coordinates or via metric distances. This lets us identify the dual
distance of the conformal metric globally with the given distance,
and see preservation of the conformal metric given a holomorphic
isometry.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetricDescent

open Topology Filter Set
open scoped UpperHalfPlane ContDiff

theorem proper (k : Kind) : ProperSpace k.Plane := by
  cases k
  · exact inferInstanceAs (ProperSpace ℂ)
  · exact inferInstanceAs (ProperSpace ℍ)

theorem connected (k : Kind) : ConnectedSpace k.Plane := by
  cases k
  · exact inferInstanceAs (ConnectedSpace ℂ)
  · exact inferInstanceAs (ConnectedSpace ℍ)

attribute [local instance] proper connected

private theorem flatLine (x y : ℂ) :
    ∃ f : ℝ → ℂ, Isometry f ∧ f 0 = x ∧ f (dist x y) = y := by
  let u := Complex.exp ((y-x).arg * Complex.I)
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  refine ⟨fun t => t • u + x, Isometry.of_dist_eq fun a b => ?_, ?_, ?_⟩
  · rw [dist_add_right, dist_eq_norm, ← sub_smul, norm_smul, hu, mul_one, dist_eq_norm]
  · simp
  · dsimp only [u]
    rw [dist_comm, dist_eq_norm, Complex.real_smul, Complex.norm_mul_exp_arg_mul_I, sub_add_cancel]

variable {k : Kind}

theorem line (x y : k.Plane) :
    ∃ f : ℝ → k.Plane, Isometry f ∧ f 0 = x ∧ f (dist x y) = y := by
  cases k
  · exact flatLine x y
  · exact Axis.line x y

theorem tile (k : Kind) :
    ∃ c : Tile k.Plane, c.target = univ ∧ ⇑c.symm = k.coord := by
  cases k
  · exact ⟨Tile.refl, rfl, rfl⟩
  · exact ⟨Tile.here UpperHalfPlane.I, rfl, rfl⟩

lemma coord_hol (k : Kind) : Hol k.coord := by
  cases k
  · exact contMDiff_id
  · exact UpperHalfPlane.contMDiff_coe

lemma factor_pos (x : k.Plane) : 0 < k.factor x := by
  cases k
  · exact zero_lt_one
  · exact inv_pos.mpr (UpperHalfPlane.im_pos x)

private lemma hyper_chord (z : ℍ) :
    ∃ f : ℍ × ℍ → ℝ, Tendsto f (𝓝 (z,z)) (𝓝 z.im⁻¹) ∧
      ∀ x y : ℍ, dist x y = f (x,y) * dist (x : ℂ) (y : ℂ) := by
  let g (p : ℍ × ℍ) := √(p.1.im * p.2.im)
  let u (p : ℍ × ℍ) := dist (p.1 : ℂ) p.2 / (2 * g p)
  have tg : Tendsto g (𝓝 (z,z)) (𝓝 z.im) := by
    have cg : Continuous g := by unfold g; fun_prop
    simpa only [g, Real.sqrt_mul_self z.im_pos.le] using cg.tendsto (z,z)
  have tu : Tendsto u (𝓝 (z,z)) (𝓝 0) := by
    have a : Tendsto (fun p : ℍ × ℍ => dist (p.1 : ℂ) p.2)
        (𝓝 (z,z)) (𝓝 (dist (z : ℂ) z)) :=
      (show Continuous (fun p : ℍ × ℍ => dist (p.1 : ℂ) p.2) by
        fun_prop).tendsto (z,z)
    simpa using! a.div (tg.const_mul 2) (mul_ne_zero two_ne_zero z.im_pos.ne')
  refine ⟨fun p => dslope Real.arsinh 0 (u p) / g p, ?_, ?_⟩
  · have h : Tendsto (dslope Real.arsinh 0) (𝓝 0) (𝓝 1) := by
      have h := Real.hasDerivAt_arsinh 0
      simpa [ContinuousAt, h.deriv] using continuousAt_dslope_same.mpr h.differentiableAt
    simpa only [one_div] using! (h.comp tu).div tg z.im_pos.ne'
  · intro x y
    rw [UpperHalfPlane.dist_eq]
    change 2 * Real.arsinh (u (x,y)) = _
    have h := sub_smul_dslope Real.arsinh 0 (u (x,y))
    rw [Real.arsinh_zero, sub_zero, sub_zero, smul_eq_mul] at h
    rw [← h]
    unfold u
    ring

lemma chord (z : k.Plane) :
    ∃ f : k.Plane × k.Plane → ℝ, Tendsto f (𝓝 (z,z)) (𝓝 (k.factor z)) ∧
      ∀ x y, dist x y = f (x,y) * dist (k.coord x) (k.coord y) := by
  cases k
  · exact ⟨fun _ => 1, tendsto_const_nhds, fun _ _ => (one_mul _).symm⟩
  · exact hyper_chord z

variable {f : ℂ → k.Plane} {z : ℂ}

def rate (f : ℂ → k.Plane) (z : ℂ) : ℝ :=
  k.factor (f z) * ‖deriv (k.coord ∘ f) z‖

private lemma coord_analytic (h : HolAt f z) : AnalyticAt ℂ (k.coord ∘ f) z :=
  holAt_iff_analyticAt.mp ((coord_hol k _).comp z h)

lemma tendsto_rate (h : HolAt f z) :
    Tendsto (fun w => dist (f w) (f z) / dist w z) (𝓝[≠] z) (𝓝 (rate f z)) := by
  obtain ⟨g, hg, he⟩ := chord (f z)
  have tg : Tendsto (fun w => g (f w, f z)) (𝓝[≠] z) (𝓝 (k.factor (f z))) :=
    hg.comp ((h.continuousAt.prodMk_nhds tendsto_const_nhds).mono_left nhdsWithin_le_nhds)
  have ts := (coord_analytic h).differentiableAt.hasDerivAt.tendsto_slope.norm
  refine (tg.mul ts).congr' ?_
  apply Eventually.of_forall
  intro w
  dsimp only
  rw [he, mul_div_assoc]
  simp [slope_def_field, dist_eq_norm]

-- Rate chain calculation and smoothness here follow/adapt
-- SurfaceMetric.Stroke (speed_eq etc.) and SurfaceMetric.Sew, here for the coordinate rate.
private lemma rate_eq (h : HolAt f z) (d : Tile k.Plane) (hd : f z ∈ d.target) :
    rate f z = rate d (d.symm (f z)) * ‖deriv (d.symm ∘ f) z‖ := by
  have e : d ∘ d.symm ∘ f =ᶠ[𝓝 z] f :=
    h.continuousAt.eventually (d.eventually_right_inverse hd)
  have hz : (d.symm ∘ f) z ∈ d.source := d.map_target hd
  have a := holAt_iff_analyticAt.mp ((d.hol_symm hd).comp z h)
  unfold rate
  rw [d.right_inv hd, ← (e.fun_comp k.coord).deriv_eq,
    ← Function.comp_assoc, deriv_comp z (coord_analytic (d.hol hz)).differentiableAt
      a.differentiableAt, norm_mul, ← mul_assoc]
  rfl

private lemma dn {c : Tile k.Plane} (h : z ∈ c.source) :
    deriv (k.coord ∘ c) z ≠ 0 := by
  obtain ⟨d, ht, hd⟩ := tile k
  rw [← hd]
  exact c.deriv_change_ne d h (ht.symm ▸ mem_univ _)

private lemma factor_smooth (h : HolAt f z) :
    ContDiffAt ℝ ∞ (k.factor ∘ f) z := by
  cases k
  · exact contDiffAt_const
  · exact (Complex.imCLM.contDiff.contDiffAt.comp z
      ((coord_analytic h).contDiffAt.restrict_scalars ℝ)).inv
        (UpperHalfPlane.im_pos _).ne'

theorem exists_gown (k : Kind) : ∃ g, Fits k id g := by
  let g : ConformalMetric k.Plane := {
    stretch c := rate c
    smooth c _ h := ((factor_smooth (c.hol h)).mul
      (((coord_analytic (c.hol h)).deriv.contDiffAt.restrict_scalars ℝ).norm ℂ (dn h))
    ).contDiffWithinAt
    pos c _ h := mul_pos (factor_pos _) (norm_pos_iff.mpr (dn h))
    compat c d _ h := rate_eq (c.hol h) d
  }
  exact ⟨g, fun c d => g.compat c d⟩

variable {g : ConformalMetric k.Plane}

lemma stretch (hg : Fits k id g) (c : Tile k.Plane) (hz : z ∈ c.source) :
    g.stretch c z = rate c z :=
  (g.compat c _ hz (Tile.mem_here _)).trans (hg c _ hz (Tile.mem_here _)).symm

lemma speed (hg : Fits k id g) (h : HolAt f z) :
    g.speed f z = rate f z := by
  rw [g.speed_eq h _ (Tile.mem_here _), rate_eq h _ (Tile.mem_here _),
    stretch hg _ ((Tile.here _).map_target (Tile.mem_here (f z)))]

theorem isom_pull {φ : k.Plane → k.Plane} (hg : Fits k id g) (h : Hol φ)
    (hi : Isometry φ) : g.Pull g φ := by
  refine (ConformalMetric.pull_iff h).mpr fun c z hz => ?_
  have a := (h _).comp z (c.hol hz)
  rw [stretch hg c hz, speed hg a]
  exact tendsto_nhds_unique (tendsto_rate (c.hol hz))
    (by simpa [Function.comp_apply, hi.dist_eq] using tendsto_rate a)

lemma coord_stretch (hg : Fits k id g) {c : Tile k.Plane} (hc : ⇑c.symm = k.coord)
    (hz : z ∈ c.source) :
    g.stretch c z = k.factor (c z) := by
  rw [stretch hg c hz, rate, ← hc,
    (show c.symm ∘ c =ᶠ[𝓝 z] id from c.eventually_left_inverse hz).deriv_eq]
  simp

lemma pitch_iff {X : Type*} [PseudoMetricSpace X] {u : k.Plane → X} {x K}
    (hg : Fits k id g) : Pitch u x K ↔ g.LipAt u x K := by
  obtain ⟨c, ht, hc⟩ := tile k
  obtain ⟨z, hz, rfl⟩ := c.surjOn (ht.symm ▸ mem_univ x)
  rw [g.lipAt_iff c hz, coord_stretch hg hc hz]
  have en : 𝓝 (c z,c z) = map (Prod.map c c) (𝓝 (z,z)) := by
    rw [nhds_prod_eq, nhds_prod_eq, ← c.map_nhds_eq hz, prod_map_map_eq]
    rfl
  obtain ⟨F, htF, heF⟩ := chord (c z)
  have te := htF.comp ((c.continuousAt hz).prodMap_nhds (c.continuousAt hz))
  have ee : ∀ᶠ p in 𝓝 (z,z),
      dist (c p.1) (c p.2) = (F ∘ Prod.map c c) p * dist p.1 p.2 := by
    have ev := c.eventually_left_inverse hz
    rw [nhds_prod_eq]
    filter_upwards [tendsto_fst.eventually ev, tendsto_snd.eventually ev] with p hp hp'
    rw [heF, ← hc, hp, hp']
    rfl
  unfold Pitch
  rw [en, tilt_map]
  refine Tilt.replace_iff ?_ ?_ (factor_pos _)
  · intro C hC
    filter_upwards [ee, te.eventually (gt_mem_nhds hC)] with p hp hp'
    exact hp.trans_le (mul_le_mul_of_nonneg_right (le_of_lt hp') dist_nonneg)
  · intro C hC
    have cp := (inv_pos.mpr (factor_pos _)).trans hC
    filter_upwards [ee, te.eventually (lt_mem_nhds
      ((inv_lt_comm₀ (factor_pos _) cp).mp hC))] with p hp hp'
    exact (inv_mul_le_iff₀ cp).mp
      ((mul_le_mul_of_nonneg_right (le_of_lt hp') dist_nonneg).trans_eq hp.symm)

theorem d_eq (hg : Fits k id g) (x y) : g.d x y = dist x y := by
  apply le_antisymm
  · apply (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp
    rw [g.ofReal_d]
    refine iSup_le fun f => iSup_le fun hf => ?_
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg]
    obtain ⟨l, hl, hx, hy⟩ := line x y
    have h (z : ℝ) : Pitch (f ∘ l) z (1*1) :=
      Pitch.chain ((pitch_iff hg).mpr (hf _))
        (Tilt.of_le (.of_forall fun _ => by rw [hl.dist_eq, one_mul]) (fun _ => dist_nonneg))
        zero_le_one
    simpa [hx, hy, abs_of_nonneg dist_nonneg] using
      dist_le_of_pitch convex_univ (fun z _ => h z) (mem_univ 0) (mem_univ (dist x y))
  · have h (x) : g.LipAt id x 1 :=
      (pitch_iff hg).mp (Tilt.refl fun _ => dist_nonneg)
    simpa using ConformalMetric.dist_le h x y

open Metric

private lemma radial (x : k.Plane) (r : ℝ) :
    ∃ (s : ℝ → ℝ) (_ : StrictMono s) (_ : s 0 = 0) (c : Tile k.Plane),
      c.target = univ ∧ closedBall (c.symm x) (s r) ⊆ c.source ∧
      ∀ y, dist (c.symm y) (c.symm x) = s (dist y x) := by
  cases k with
  | flat =>
    exact ⟨id, strictMono_id, rfl, Tile.refl, rfl, subset_univ _, fun y => rfl⟩
  | hyp =>
    change ℍ at x
    change ∃ (s : ℝ → ℝ) (_ : StrictMono s) (_ : s 0 = 0) (c : Tile ℍ),
      c.target = univ ∧ closedBall (c.symm x) (s r) ⊆ c.source ∧
      ∀ y, dist (c.symm y) (c.symm x) = s (dist y x)
    obtain ⟨c, cs, ct, cr⟩ := Axis.centered x
    have cx : c.symm x = 0 := by simpa using cr x
    refine ⟨_, Axis.radius_strict, by simp, c, ct, ?_, ?_⟩
    · rw [cx, cs]
      exact closedBall_subset_ball (Real.tanh_lt_one _)
    · exact fun y => by rw [cx, dist_zero_right]; exact cr y

theorem disk (x : k.Plane) {r : ℝ} (hr : 0 < r) :
    ∃ c : Tile k.Plane, closedBall 0 1 ⊆ c.source ∧ c 0 = x ∧
      c '' closedBall 0 1 = closedBall x r ∧ c '' sphere 0 1 = sphere x r := by
  obtain ⟨s, sm, s0, c, ct, cs, cr⟩ := radial x r
  have p : 0 < s r := s0 ▸ sm hr
  let e := IsometryEquiv.addRight (c.symm x)
  let f : ℂ → ℂ := e ∘ (s r • ·)
  have ez : e 0 = c.symm x := zero_add _
  have fb : f '' closedBall 0 1 = closedBall (c.symm x) (s r) := by
    unfold f
    rw [image_comp, smul_image_closedBall p.ne',
      smul_zero, mul_one, Real.norm_of_nonneg p.le, e.image_closedBall, ez]
  have fs : f '' sphere 0 1 = sphere (c.symm x) (s r) := by
    unfold f
    rw [image_comp, smul_image_sphere p.ne',
      smul_zero, mul_one, Real.norm_of_nonneg p.le, e.image_sphere, ez]
  refine ⟨c.affine (s r) (c.symm x) (by exact_mod_cast p.ne'), ?_, ?_, ?_, ?_⟩
  · change _ ⊆ f ⁻¹' c.source
    exact image_subset_iff.mp (fb ▸ cs)
  · simp only [Tile.coe_affine, mul_zero, zero_add]
    exact c.right_inv (ct.symm ▸ mem_univ _)
  · change (c ∘ f) '' _ = _
    rw [image_comp, fb, c.image_eq_target_inter_inv_preimage cs, ct, univ_inter]
    ext y
    rw [mem_preimage, mem_closedBall, mem_closedBall, cr, sm.le_iff_le]
  · change (c ∘ f) '' _ = _
    rw [image_comp, fs, c.image_eq_target_inter_inv_preimage
      (sphere_subset_closedBall.trans cs), ct, univ_inter]
    ext y
    rw [mem_preimage, mem_sphere, mem_sphere, cr, sm.injective.eq_iff]

private theorem flatMove (x y : ℂ) :
    ∃ φ, Hol φ ∧ Function.Surjective φ ∧ Isometry φ ∧ φ x = y ∧
      ∀ z, dist z (φ z) ≤ 2 * Real.exp (2 * dist x z) * dist x y := by
  let e := IsometryEquiv.addRight (y-x)
  refine ⟨fun z => z + (y-x), contMDiff_id.add contMDiff_const,
    e.surjective, e.isometry, ?_, ?_⟩
  · change x + _ = y
    abel
  intro z
  have h : 1 ≤ 2 * Real.exp (2 * dist x z) :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_exp (by positivity))
  apply le_trans _ (le_mul_of_one_le_left dist_nonneg h)
  simp [dist_eq_norm]

theorem move (x y : k.Plane) :
    ∃ φ, Hol φ ∧ Function.Surjective φ ∧ Isometry φ ∧ φ x = y ∧
      ∀ z, dist z (φ z) ≤ 2 * Real.exp (2 * dist x z) * dist x y := by
  cases k
  · exact flatMove x y
  · exact Axis.move x y

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetricDescent
