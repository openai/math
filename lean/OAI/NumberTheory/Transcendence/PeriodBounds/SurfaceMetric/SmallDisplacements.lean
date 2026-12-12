/-
Credit for tiny calculation (`upper`, two tactic lines; compare the simp finishing
`vAdd_apply_of_mem_strictPeriods`). Treat as modified adaptation from
Mathlib.NumberTheory.ModularForms.Identities (pinned Mathlib). Original notice:

Copyright (c) 2024 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Surfaces
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Axes
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.FiniteMaps
import Mathlib.Geometry.Manifold.Complex
import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import Mathlib.Analysis.Matrix.Normed
import Mathlib.NumberTheory.ModularForms.Cusps


noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.ShortDisplacements

open Set Topology Filter Matrix UpperHalfPlane
open scoped MatrixGroups

local notation "G" => SL(2, ℝ)

/-! ### Möbius representation -/

open Axis in
-- Like ListowIso.stiff (two-point matching). Here for global isometries
-- simplifying with maximum principle on the punctured domain.
private lemma two_points {f : ℍ → ℍ} (hf : Hol f) (hi : Isometry f)
    (hI : f I = I) {a} (ha : a ≠ I) (hea : f a = a) (x : ℍ) :
    f x = x := by
  by_cases hx : x = I
  · exact hx ▸ hI
  let U : Set ℍ := {I}ᶜ
  have : ConnectedSpace U :=
    (FiniteSurfaceMaps.removal .subtypeVal (by simp [U])).2.mpr inferInstance
  have uc : IsPreconnected U := isPreconnected_iff_preconnectedSpace.mpr inferInstance
  let φ := diskCoord ∘ f
  let q := φ / diskCoord
  have nz z (hz : z ∈ U) : diskCoord z ≠ 0 :=
    (disk_injective.ne hz).trans_eq (by simp [diskCoord])
  have one z (hz : z ∈ U) : ‖q z‖ = 1 := by
    simp only [q, Pi.div_apply, norm_div]
    rw [div_eq_one_iff_eq (norm_ne_zero_iff.mpr (nz z hz))]
    simp only [φ, Function.comp_apply, norm_disk]
    rw [← hi.dist_eq z I, hI]
  have hd z (hz : z ∈ U) : HolAt q z :=
    ((disk_hol.comp hf) z).div₀ (disk_hol z) (nz z hz)
  have h : q x = q a :=
    MDifferentiableOn.eqOn_of_isPreconnected_of_isMaxOn_norm
      (fun z hz => ((hd z hz).mdifferentiableAt (by simp)).mdifferentiableWithinAt)
      uc isOpen_compl_singleton ha (fun z hz => ((one z hz).trans (one a ha).symm).le) hx
  apply disk_injective
  simpa only [q, φ, Pi.div_apply, Function.comp_apply, hea,
    div_self (nz a ha), div_eq_one_iff_eq (nz x hx)] using h

open Axis in
public lemma matrix_rep {f : ℍ → ℍ} (hf : Hol f) (hi : Isometry f) :
    ∃ g : G, ∀ z : ℍ, g • z = f z := by
  obtain ⟨g,h,j⟩ := axialUp (f I) (f (up 1))
  have d := dist_up (t := 1) zero_le_one
  have ne : up 1 ≠ I := dist_ne_zero.mp (d.trans_ne one_ne_zero)
  rw [hi.dist_eq, dist_comm, d] at j
  exact ⟨g⁻¹, fun z => inv_smul_eq_iff.mpr (two_points ((smul_hol g).comp hf)
    ((isometry_smul ℍ g).comp hi) h ne j z).symm⟩

/-! ### Trace and proximity -/

variable {a b g : G}

public lemma via (g : G) (z : ℍ) : g.toGL • z = g • z := rfl

private lemma positive (g : G) : 0 < g.toGL.val.det :=
  (show g.toGL.val.det = 1 from g.property).symm ▸ zero_lt_one

private lemma central (ht : 0 ≤ g.val.trace)
    (hg : g.toGL ∈ Subgroup.center _) : g = 1 := by
  obtain ⟨r, hr, e⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp (g.toGL_mem_center_iff.mp hg)
  rcases sq_eq_one_iff.mp (by simpa using hr : r^2 = 1) with rfl|rfl
  · exact Subtype.ext ((map_one _).symm.trans e).symm
  rw [← e] at ht
  norm_num at ht

private lemma ell (u : GL (Fin 2) ℝ) :
    u.IsElliptic ↔ u.val.trace^2 - 4 * u.val.det < 0 := by
  rw [← discr_fin_two]; rfl

private lemma ell' (g : G) : g.toGL.IsElliptic ↔ g.val.trace^2 < 4 := by
  rw [ell, show g.toGL.val = g.val from rfl, g.property, mul_one, sub_neg]

private lemma fixed (ht : 2 ≤ g.val.trace) {z : ℍ} (hz : g • z = z) : g = 1 := by
  apply central (by linarith)
  by_contra h
  have d := (ell' _).mp (isElliptic_of_exists_smul_eq_self (positive g) h ⟨z,(via g z).trans hz⟩)
  nlinarith only [d, ht]

private lemma high_trace (ht : 0 ≤ g.val.trace)
    (hf : ∀ z : ℍ, g • z ≠ z) : 2 ≤ g.val.trace := by
  by_contra! h
  have d := (ell' g).mpr (by nlinarith)
  exact hf _ ((via g _).symm.trans ((gl_smul_eq_self_iff_eq_fixedPt (positive g) d).mpr rfl))

public theorem representation {f : ℍ → ℍ} (hf : Hol f) (hi : Isometry f)
    (hn : ∀ z, f z ≠ z) :
    ∃ g : G, 2 ≤ g.val.trace ∧ ∀ z : ℍ, g • z = f z := by
  obtain ⟨g, r⟩ := matrix_rep hf hi
  wlog h : 0 ≤ g.val.trace generalizing g
  · apply this (g := -g)
    · intro z
      rw [← r, ← via, show (-g).toGL = -g.toGL from Units.ext rfl,
        UpperHalfPlane.neg_smul, via]
    · simpa using (lt_of_not_ge h).le
  exact ⟨g, high_trace h fun z => r z ▸ hn z, r⟩

private lemma ct : Continuous (fun g : G => g.val.trace) :=
  continuous_subtype_val.matrix_trace

private lemma near {P : G → Prop} (hp : ∀ᶠ g in 𝓝 1, P g) :
    ∃ δ > 0, ∀ g : G, 2 ≤ g.val.trace → dist (g • I) I < δ → P g := by
  have h := isProperMap_smul_I.isClosedMap.eventually_nhds_fiber
    (p := fun g => 2 ≤ g.val.trace → P g) I (fun g hg => by
      rcases le_or_gt 2 g.val.trace with t|t
      · rw [fixed t hg]
        exact hp.mono fun _ p _ => p
      · exact ((ct.continuousAt (x := g)).eventually (gt_mem_nhds t)).mono
          fun _ lt ge => (not_lt.mpr ge lt).elim)
  obtain ⟨δ,d,b⟩ := Metric.eventually_nhds_iff_ball.mp h
  exact ⟨δ,d,fun g t l => b _ l g rfl t⟩

/-! ### Displacement of commuting elements -/

private def disp (g : G) (z : ℍ) := Real.sinh (dist (g • z) z / 2)

private def err (g : G) (z : ℂ) :=
  (g.val 0 0 : ℂ) * z + g.val 0 1 - ((g.val 1 0 : ℂ) * z + g.val 1 1) * z

private lemma formula (g : G) (z : ℍ) : disp g z = ‖err g z‖ / (2 * z.im) := by
  rw [disp, sinh_half_dist, ← via, im_smul_eq_div_normSq, coe_smul_of_det_pos (positive g),
    dist_eq_norm, div_sub' (denom_ne_zero _ _), norm_div,
    show g.toGL.det.val = 1 from g.property, abs_one, one_mul, div_mul_eq_mul_div,
    ← pow_two, Complex.normSq_eq_norm_sq, Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq z.im_pos.le, Real.sqrt_sq (norm_nonneg _),
    ← mul_div_assoc, div_div_div_cancel_right₀ (norm_ne_zero_iff.mpr (denom_ne_zero _ _))]
  rfl

private lemma cross_err (h : Commute a b) (z w : ℂ) :
    err a z * err b w = err b z * err a w := by
  have e (i j : Fin 2) := congrArg (fun g : G => (g.val i j : ℂ)) h.eq
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Complex.ofReal_add, Complex.ofReal_mul] at e
  unfold err
  linear_combination
    (z-w) * e 0 1 + (z^2-w^2) * e 0 0 - (z^2*w-z*w^2) * e 1 0

private lemma cross (h : Commute a b) (z w) :
    disp a z * disp b w = disp b z * disp a w := by
  rw [formula, formula, formula, formula, div_mul_div_comm, div_mul_div_comm,
    ← norm_mul, ← norm_mul, cross_err h]

private lemma compare (ha : Commute a g) (hb : Commute b g)
    (hg : ∀ z : ℍ, g • z ≠ z) (z w : ℍ) :
    dist (a • z) z ≤ dist (b • z) z ↔ dist (a • w) w ≤ dist (b • w) w := by
  have hp v : 0 < disp g v :=
    Real.sinh_pos_iff.mpr (half_pos (dist_pos.mpr (hg v)))
  have iff v : disp a v ≤ disp b v ↔ dist (a • v) v ≤ dist (b • v) v :=
    Real.sinh_le_sinh.trans (div_le_div_iff_of_pos_right zero_lt_two)
  rw [← iff, ← iff, ← mul_le_mul_iff_left₀ (hp w), cross ha, cross hb,
    mul_le_mul_iff_right₀ (hp z)]

/-! ### Small commutator -/

open scoped commutatorElement
section
open scoped Matrix.Norms.Operator

local instance : MetricSpace G :=
  inferInstanceAs (MetricSpace {m : Matrix (Fin 2) (Fin 2) ℝ // m.det = 1})

private lemma size (g : G) : dist g 1 = ‖g.val - 1‖ :=
  dist_eq_norm g.val _

private lemma comm (a b : G) :
    dist ⁅a,b⁆ 1 ≤ 2 * ‖a⁻¹.val‖ * ‖b⁻¹.val‖ * dist a 1 * dist b 1 := by
  simp only [size]
  have h := norm_commutator_units_sub_one_le a.toGL b.toGL
  rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul] at h
  exact h

private def FitSize (r : ℝ) : Prop :=
  (∀ a : G, dist a 1 < r → 0 ≤ a.val.trace) ∧
  ∀ a b : G, dist a 1 < r → dist b 1 < r → dist ⁅a,b⁆ 1 ≤ 2⁻¹ * dist b 1

private lemma fit : ∃ r > 0, FitSize r := by
  have i : Continuous (fun a : G => ‖a⁻¹.val‖) :=
    ((show Continuous (fun a : G => a.val) from continuous_subtype_val).comp continuous_inv).norm
  let c (t : G × G) := 2 * ‖t.1⁻¹.val‖ * ‖t.2⁻¹.val‖ * dist t.1 1
  have h : Continuous c :=
    ((continuous_const.mul (i.comp continuous_fst)).mul
      (i.comp continuous_snd)).mul (continuous_fst.dist continuous_const)
  have p : ∀ᶠ t : G × G in 𝓝 (1,1), 0 < t.1.val.trace ∧ c t < 2⁻¹ :=
    ((ct.comp continuous_fst).continuousAt.eventually
      (lt_mem_nhds (by norm_num))).and
    (h.continuousAt.eventually (gt_mem_nhds (by simp [c])))
  obtain ⟨r, hr, e⟩ := Metric.eventually_nhds_iff_ball.mp p
  have m (a b : G) (ha : dist a 1 < r) (hb : dist b 1 < r) :=
    e (a,b) (max_lt_iff.mpr ⟨ha,hb⟩)
  exact ⟨r,hr,fun a ha => (m a a ha ha).1.le,
    fun a b ha hb => (comm a b).trans
      (mul_le_mul_of_nonneg_right (m a b ha hb).2.le dist_nonneg)⟩

variable {S : Type} [TopologicalSpace S] {p : ℍ → S}
variable {r : ℝ}

private def candidates (p : ℍ → S) (r : ℝ) : Set G :=
  { g | dist g 1 < r ∧ (∀ z, p (g • z) = p z) ∧ g ≠ 1 }

private lemma free (hp : IsCoveringMap p) (fit : FitSize r)
    (h : g ∈ candidates p r) (z : ℍ) : g • z ≠ z := by
  intro e
  have inv := hp.eq_of_comp_eq (isometry_smul ℍ g).continuous continuous_id
    (funext h.2.1) z e
  apply h.2.2
  exact central (fit.1 _ h.1)
    (forall_smul_eq_self_iff_mem_center.mp fun w => (via g w).trans (congrFun inv w))

private lemma center (hp : IsCoveringMap p) (fit : FitSize r)
    (hne : (candidates p r).Nonempty) :
    ∃ g ∈ candidates p r, ∀ a ∈ candidates p r, Commute a g := by
  let X := candidates p r
  have pos : 0 < Metric.infDist 1 X := by
    apply (Metric.infDist_pos_iff_notMem_closure hne).mp
    obtain ⟨U,u,i,j⟩ := hp.isLocalHomeomorph.isLocallyInjective I
    have e : IsOpen ((fun a : G => a • I) ⁻¹' U) :=
      u.preimage (continuous_id.smul continuous_const)
    intro c
    obtain ⟨a, ha, m⟩ := mem_closure_iff.mp c _ e (by simpa using i)
    exact free hp fit m I (j ha i (m.2.1 I))
  obtain ⟨g,hg,l⟩ := (Metric.infDist_lt_iff hne).mp (lt_two_mul_self pos)
  rw [dist_comm] at l
  refine ⟨g, hg, fun a ha => commutatorElement_eq_one_iff_commute.mp ?_⟩
  by_contra h
  have d := fit.2 a g ha.1 hg.1
  have m : ⁅a,g⁆ ∈ X := by
    refine ⟨by linarith [hg.1, dist_nonneg (x := g) (y := 1)], fun z => ?_, h⟩
    simp only [commutatorElement_def, mul_smul, ha.2.1, hg.2.1]
    rw [← ha.2.1, smul_inv_smul, ← hg.2.1, smul_inv_smul]
  have := Metric.infDist_le_dist_of_mem (x := 1) m
  rw [dist_comm] at this
  linarith

-- Public vocabulary
@[expose] public def DeckIsometry (p : ℍ → S) (f : ℍ → ℍ) : Prop :=
  Hol f ∧ Isometry f ∧ (∀ z, p (f z) = p z) ∧ ∀ z, f z ≠ z

private lemma rigI :
    ∃ δ > 0, ∀ (q : ℍ → S), IsCoveringMap q →
      ∀ f g, DeckIsometry q f → DeckIsometry q g →
      dist (f I) I < δ → dist (g I) I < δ →
      ∀ z w, dist (f z) z ≤ dist (g z) z ↔ dist (f w) w ≤ dist (g w) w := by
  obtain ⟨r,rp,fit⟩ := fit
  obtain ⟨δ,d,h⟩ := near (Metric.ball_mem_nhds (1 : G) rp)
  refine ⟨δ,d,fun q hq f g hf hg uf ug z w => ?_⟩
  have lift u (hu : DeckIsometry q u) (uu : dist (u I) I < δ) :
      ∃ a ∈ candidates q r, u = (a • ·) := by
    obtain ⟨a,t,e⟩ := representation hu.1 hu.2.1 hu.2.2.2
    refine ⟨a, ⟨h _ t ((e I) ▸ uu), fun z => e z ▸ hu.2.2.1 z, ?_⟩, (funext e).symm⟩
    rintro rfl; exact hu.2.2.2 I ((e I).symm.trans (one_smul G _))
  obtain ⟨a,ha,rfl⟩ := lift f hf uf
  obtain ⟨b,hb,rfl⟩ := lift g hg ug
  obtain ⟨c,m,k⟩ := center hq fit ⟨_,ha⟩
  exact compare (k a ha) (k b hb) (free hq fit m) z w

end

variable {S : Type} [TopologicalSpace S] {p : ℍ → S}

private def bend (a : G) (f : ℍ → ℍ) := fun z => a⁻¹ • f (a • z)

omit [TopologicalSpace S] in
private lemma bend_move {f : ℍ → ℍ} (hf : DeckIsometry p f) (a : G) :
    DeckIsometry (p ∘ (a • ·)) (bend a f) := by
  refine ⟨(Axis.smul_hol _).comp (hf.1.comp (Axis.smul_hol _)),
    (isometry_smul ℍ _).comp (hf.2.1.comp (isometry_smul ℍ _)), ?_, ?_⟩
  · intro z; simp [bend, hf.2.2.1]
  · intro z e
    exact hf.2.2.2 _ (inv_smul_eq_iff.mp e)

private lemma dist_bend (a : G) (f : ℍ → ℍ) (z) :
    dist (bend a f z) z = dist (f (a • z)) (a • z) := by
  rw [← (isometry_smul ℍ a).dist_eq, bend, smul_inv_smul]

public theorem rigidity (hp : IsCoveringMap p) :
    ∃ δ > 0, ∀ (x : ℍ) f g, DeckIsometry p f → DeckIsometry p g →
      dist (f x) x < δ → dist (g x) x < δ →
      ∀ z w, dist (f z) z ≤ dist (g z) z ↔ dist (f w) w ≤ dist (g w) w := by
  obtain ⟨δ,d,h⟩ := rigI (S := S)
  refine ⟨δ,d,fun x f g hf hg uf ug z w => ?_⟩
  let a := x.toSL2R
  have e : a • I = x := x.toSL2R_smul_I
  have := h _ (hp.comp_homeomorph (Homeomorph.smul a))
    _ _ (bend_move hf a) (bend_move hg a) (by rwa [dist_bend,e]) (by rwa [dist_bend,e])
    (a⁻¹ • z) (a⁻¹ • w)
  simpa only [dist_bend, smul_inv_smul] using this

/-! ### Movers with arbitrarily small displacement are parabolic -/

public lemma conjug_trace (a g : G) :
    (a⁻¹ * g * a).val.trace = g.val.trace := by
  have h := trace_units_conj' a.toGL g.val
  rw [← map_inv] at h
  exact h

public theorem parabolic {f : ℍ → ℍ} (hf : Hol f) (hi : Isometry f)
    (hn : ∀ z, f z ≠ z) (tiny : ∀ δ > 0, ∃ z, dist (f z) z < δ) :
    ∃ g : G, g.val.trace = 2 ∧ ∀ z : ℍ, g • z = f z := by
  obtain ⟨g,t,m⟩ := representation hf hi hn
  refine ⟨g, ?_, m⟩
  by_contra! he
  have : (1 : G).val.trace < g.val.trace := by simpa using t.lt_of_ne he.symm
  obtain ⟨δ,d,h⟩ := near (ct.continuousAt.eventually (gt_mem_nhds this))
  obtain ⟨z,hz⟩ := tiny δ d
  let a := z.toSL2R
  have e : a • I = z := z.toSL2R_smul_I
  specialize h (a⁻¹ * g * a) (by rwa [conjug_trace]) (by
    rwa [mul_smul, mul_smul, ← (isometry_smul ℍ a).dist_eq,
      smul_inv_smul, e, m])
  exact lt_irrefl _ ((conjug_trace a g).symm.trans_lt h)

open Matrix.GeneralLinearGroup

private lemma parabolic_GL (u : GL (Fin 2) ℝ)
    (hd : u.val.det = 1) (ht : u.val.trace = 2) (hi : u • I ≠ I) : u.IsParabolic := by
  constructor
  · exact fun h => hi (forall_smul_eq_self_iff_mem_center.mpr
      (mem_center_iff_val_mem_range_scalar.mpr h) I)
  · rw [discr_fin_two, hd, ht]
    norm_num

-- Also inline (another one-line calc) in Mathlib's vAdd_apply_of_mem_strictPeriods.
private lemma upper (x : ℝ) (z : ℍ) : upperRightHom x • z = x +ᵥ z := by
  rw [gl_smul_eq_iff_num_eq]
  simp [σ, num, denom, add_comm]

private lemma translate (u : GL (Fin 2) ℝ) (hd : u.det = 1) (hu : u.IsParabolic) :
    ∃ (b : G) (x : ℝ), x ≠ 0 ∧ ∀ z : ℍ, u • (b • z) = b • (x +ᵥ z) := by
  obtain ⟨b, h⟩ := OnePoint.exists_mem_SL2 ℝ u.parabolicFixedPoint
  let v := b.toGL
  have tri : (v⁻¹ * u * v) • (OnePoint.infty : OnePoint ℝ) = OnePoint.infty := by
    rw [mul_smul, mul_smul, inv_smul_eq_iff, hu.smul_eq_self_iff]
    exact h
  have hv : (v⁻¹ * u * v).det = 1 := by rw [map_mul, map_mul, hd, map_inv, mul_one, inv_mul_cancel]
  rcases (isParabolic_iff_of_upperTriangular_of_det (.inl hv)
      (OnePoint.smul_infty_eq_self_iff.mp tri)).mp
      ((isParabolic_conj_iff' ..).mpr hu) with w|w
  all_goals
    obtain ⟨x,n,e⟩ := w
    refine ⟨b,x,n, fun z => ?_⟩
    rw [← via, ← via]
    change _ = v • _
    rw [← inv_smul_eq_iff, ← mul_smul, ← mul_smul, e]
  · rw [upper]
  · rw [UpperHalfPlane.neg_smul, upper]

private lemma zoom (r : ℝ) (hr : 0 < r) :
    ∃ a : G, ∀ (x : ℝ) (z : ℍ),
      a • (x +ᵥ z) = (r*x) +ᵥ (a • z) := by
  let o : ℍ := ⟨⟨0,r⟩, hr⟩
  obtain ⟨u,v,h⟩ := exists_SL2_smul_eq_of_apply_zero_one_eq_zero o.toSL2R rfl
  replace h : ∀ z : ℍ, o.toSL2R • z = v +ᵥ (u • z) := congrFun h
  have k := congrArg UpperHalfPlane.im (h I)
  rw [toSL2R_smul_I, vadd_im, pos_real_im, I_im, mul_one] at k
  refine ⟨o.toSL2R, fun x z => ?_⟩
  apply UpperHalfPlane.ext
  rw [h, h, coe_vadd, coe_pos_real_smul, coe_vadd, coe_vadd,
    coe_vadd, coe_pos_real_smul, Complex.ofReal_mul, show u.val = r from k.symm]
  simp only [Complex.real_smul]
  ring

public theorem normal {f : ℍ → ℍ} (hf : Hol f) (hi : Isometry f)
    (hn : ∀ z, f z ≠ z) (tiny : ∀ δ > 0, ∃ z, dist (f z) z < δ) :
    ∃ (g : G) (s : ℝ), |s| = 1 ∧ ∀ z : ℍ, f (g • z) = g • (s +ᵥ z) := by
  obtain ⟨g,h,m⟩ := parabolic hf hi hn tiny
  obtain ⟨b,x,n,e⟩ := translate g.toGL (Units.ext g.property)
    (parabolic_GL _ g.property h (by rw [via, m]; exact hn I))
  obtain ⟨a, h⟩ := zoom _ (abs_pos.mpr n)
  refine ⟨b * a,x/|x|,by rw [abs_div, abs_abs, div_self (abs_ne_zero.mpr n)], fun z => ?_⟩
  rw [mul_smul, mul_smul, ← m, ← via, e, h, mul_div_cancel₀ _ (abs_ne_zero.mpr n)]

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.ShortDisplacements
