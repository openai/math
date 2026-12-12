module

public import OAI.NumberTheory.Transcendence.Curves.Integrals.WordDeriv
public import OAI.NumberTheory.Transcendence.Curves.Integrals.Pole
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Tangential holonomy on a punctured line, I: gauge solution at a finite endpoint

Alphabet: the finite poles `p i`; forms `dlog(z-p i)`. For `x` an arbitrary
center, take the star domain obtained by cutting the plane from every finite
pole (other than `x`) out along the ray away from `x`. On it take the holomorphic
gauge `G`, normalized to `1` at `x`, reducing the KZ system to `R dlog(z-x)`
with `R = X i` if `x = p i` and zero if `x` is ordinary. The resulting frame
`F(z, w) = G(z) * exp(w • R)` will describe transport from the endpoint
`(x, d)`, for `w` a logarithm of `(z-x)/d`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Tangent

open Set Series Topology Filter

variable {α : Type} (p : α ↪ ℂ)

/-- Slitted domain centered at `x`. -/
def slit (x : ℂ) : Set ℂ :=
  {z | ∀ i, x ≠ p i → (z-p i) / (x-p i) ∈ Complex.slitPlane}

variable (x : ℂ)

theorem mem_slit : x ∈ slit p x := by
  intro i hi
  simp [sub_ne_zero.mpr hi]

theorem isOpen_slit [Finite α] : IsOpen (slit p x) := by
  apply isOpen_iff_forall_mem_open.mpr
  let U (i : {i | x ≠ p i}) :=
    (fun z => (z - p i) / (x - p i)) ⁻¹' Complex.slitPlane
  intro z hz
  exact ⟨⋂ i, U i, fun w hw i hi => mem_iInter.mp hw ⟨i, hi⟩,
    isOpen_iInter_of_finite (fun i => Complex.isOpen_slitPlane.preimage (by fun_prop)),
    mem_iInter.mpr (fun i => hz i i.prop)⟩

theorem starConvex_slit : StarConvex ℝ x (slit p x) := by
  intro z hz a b ha hb he i hi
  have := Complex.starConvex_one_slitPlane (hz i hi) ha hb he
  rw [show a • x + b • z - p i = a • (x - p i) + b • (z - p i) by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, he, one_smul],
    add_div, smul_div_assoc, smul_div_assoc, div_self (sub_ne_zero.mpr hi)]
  exact this

theorem connected_slit : IsPathConnected (slit p x) :=
  (starConvex_slit p x).isPathConnected (mem_slit p x)

theorem sub_ne_zero_of_slit {z} (hz : z ∈ slit p x) (i : α) (hi : x ≠ p i) :
    z - p i ≠ 0 :=
  fun h => Complex.slitPlane_ne_zero (hz i hi) (by rw [h, zero_div])

theorem ordinary_of_slit {z} (hz : z ∈ slit p x) (hne : z ≠ x) :
    z ∈ poleDomain p := by
  rintro ⟨i, rfl⟩
  exact sub_ne_zero_of_slit p x hz i hne.symm (by simp)

theorem slit_subset (hx : x ∈ poleDomain p) : slit p x ⊆ poleDomain p := by
  intro z hz
  obtain rfl | he := eq_or_ne z x
  · exact hx
  · exact ordinary_of_slit p x hz he

theorem slit_of_segment {z}
    (h : ∀ i, x ≠ p i → p i ∉ segment ℝ x z) : z ∈ slit p x := by
  intro i hi
  let r := (z - p i) / (x - p i)
  by_contra hn
  have h0 : r.re ≤ 0 := le_of_not_gt (fun hr => hn (.inl hr))
  have hr : (r.re : ℂ) = r :=
    Complex.ext (by simp) (by
      simp only [Complex.ofReal_im]
      exact (not_not.mp (fun h => hn (.inr h))).symm)
  have he : (r.re : ℂ) * (x - p i) = z - p i := by
    rw [hr, div_mul_cancel₀ _ (sub_ne_zero.mpr hi)]
  have hd : 0 < 1-r.re := by linarith
  apply h i hi
  refine ⟨-r.re / (1-r.re), 1/(1-r.re), div_nonneg (neg_nonneg.mpr h0) hd.le, by positivity, ?_, ?_⟩
  · field_simp; ring
  · simp only [Complex.real_smul]
    push_cast
    have hn : 1 - (r.re : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
    linear_combination -he

/-- Matrix-free connection coefficient at an ordinary point. -/
def coeff (z : ℂ) : Words ℂ α :=
  letters (fun i => (z - p i)⁻¹)

@[simp] theorem aug_coeff (z) : aug (coeff p z) = 0 := by simp [coeff]

theorem analytic_coeff {z} (hz : z ∈ poleDomain p) (l) :
    AnalyticAt ℂ (fun t => coeff p t l) z := by
  rcases l with _|⟨i, _|_⟩ <;> simp [coeff]
  · exact analyticAt_const
  · exact (analyticAt_id.sub analyticAt_const).inv
      (sub_ne_zero.mpr (fun h => hz ⟨i, h.symm⟩))
  · exact analyticAt_const

/-- Coefficient against `dlog(z-x)`. -/
def scaled (z : ℂ) : Words ℂ α :=
  letters (fun i => if x = p i then 1 else (z-x)/(z-p i))

abbrev residue : Words ℂ α := scaled p x x

@[simp] theorem aug_scaled (z) : aug (scaled p x z) = 0 := by simp [scaled]
@[simp] theorem aug_residue : aug (residue p x) = 0 := aug_scaled ..

theorem residue_singleton (i) :
    residue p x [i] = if x = p i then 1 else 0 := by simp [residue, scaled]

theorem residue_eq_zero (hx : x ∈ poleDomain p) : residue p x = 0 := by
  have h (i) : x ≠ p i := fun e => hx ⟨i, e.symm⟩
  simp [residue, scaled, h]

theorem residue_eq_X (i : α) (hx : x = p i) : residue p x = X i := by
  classical
  subst x
  rw [residue, scaled, ← letters_pi_single]
  congr 1
  funext j
  simp [Pi.single_apply, eq_comm]

theorem scaled_eq_smul {z : ℂ} (hne : z ≠ x) :
    scaled p x z = (z - x) • coeff p z := by
  rw [scaled, coeff, ← letters_smul]
  congr 1
  funext i
  split
  · next hi => rw [← hi, mul_inv_cancel₀ (sub_ne_zero.mpr hne)]
  · rw [div_eq_mul_inv]

theorem analytic_scaled (l) :
    AnalyticOnNhd ℂ (fun z => scaled p x z l) (slit p x) := by
  intro z hz
  rcases l with _|⟨i, _|_⟩ <;> simp [scaled]
  · exact analyticAt_const
  · by_cases hi : x = p i
    · simp_rw [ite_eq_left hi]; exact analyticAt_const
    · simp_rw [ite_eq_right hi]
      exact (analyticAt_id.sub analyticAt_const).div
        (analyticAt_id.sub analyticAt_const) (sub_ne_zero_of_slit p x hz i hi)
  · exact analyticAt_const

variable [Finite α]

theorem exists_gauge :
    ∃ G, IsLogGauge (slit p x) x (scaled p x) G := by
  have : ContractibleSpace (slit p x) :=
    (starConvex_slit p x).contractibleSpace ⟨_, mem_slit p x⟩
  exact exists_log_gauge (isOpen_slit p x) (mem_slit p x)
    (fun _ _ => aug_scaled ..) (analytic_scaled p x)

def gauge : ℂ → Words ℂ α := (exists_gauge p x).choose

theorem gauge_spec : IsLogGauge (slit p x) x (scaled p x) (gauge p x) :=
  (exists_gauge p x).choose_spec

theorem analytic_gauge (l) : AnalyticOnNhd ℂ (fun z => gauge p x z l) (slit p x) :=
  (gauge_spec p x).analytic l

@[simp] theorem gauge_center : gauge p x x = 1 := (gauge_spec p x).center

theorem aug_gauge {z} (hz : z ∈ slit p x) : aug (gauge p x z) = 1 :=
  (gauge_spec p x).aug (isOpen_slit p x) (connected_slit p x).isConnected.isPreconnected
    (mem_slit p x) (fun _ _ => aug_scaled ..) z hz

theorem gauge_unique {H} (h : IsLogGauge (slit p x) x (scaled p x) H) :
    EqOn (gauge p x) H (slit p x) :=
  (gauge_spec p x).unique (isOpen_slit p x) (connected_slit p x).isConnected.isPreconnected
    (mem_slit p x) (fun _ _ => aug_scaled ..) h

theorem deriv_gauge_ne {z} (hz : z ∈ slit p x) (hne : z ≠ x) :
    HasCoeffDerivAt (gauge p x) (coeff p z * gauge p x z -
      (z-x)⁻¹ • (gauge p x z * residue p x)) z := by
  have h := (gauge_spec p x).eqn z hz hne
  rw [scaled_eq_smul p x hne, smul_sub, smul_mul_assoc,
    inv_smul_smul₀ (sub_ne_zero.mpr hne)] at h
  exact h

theorem deriv_gauge (hx : x ∈ poleDomain p) {z} (hz : z ∈ slit p x) :
    HasCoeffDerivAt (gauge p x) (coeff p z * gauge p x z) z := by
  intro l
  have hc : ∀ m, AnalyticOnNhd ℂ (fun z => coeff p z m) (slit p x) :=
    fun _ _ hw => analytic_coeff p (slit_subset p x hx hw) _
  have h := analytic_ext_except (x := x) (isOpen_slit p x)
    ((analytic_gauge p x l).deriv)
    (analytic_mul hc (analytic_gauge p x) l)
    (fun _ hw hn => by simpa [residue_eq_zero p x hx] using (deriv_gauge_ne p x hw hn l).deriv)
    z hz
  rw [← h]
  exact (analytic_gauge p x l z hz).differentiableAt.hasDerivAt

def frame (z w : ℂ) : Words ℂ α :=
  gauge p x z * exp (w • residue p x)

theorem aug_frame {z} (hz : z ∈ slit p x) (w) : aug (frame p x z w) = 1 := by
  simp [frame, aug_gauge p x hz]

theorem frame_eq_gauge (hx : x ∈ poleDomain p) (z w) :
    frame p x z w = gauge p x z := by simp [frame, residue_eq_zero p x hx]

theorem frame_add (z w u) :
    frame p x z (w+u) = frame p x z w * exp (u • residue p x) := by
  simp [frame, exp_add_smul, mul_assoc]

theorem deriv_frame {K : Type*} [NontriviallyNormedField K] [NormedAlgebra K ℂ]
    {z w : K → ℂ} {t : K} (hz : z t ∈ slit p x) (hne : z t ≠ x) {d : ℂ}
    (hd : HasDerivAt z d t) (hw : HasDerivAt w (d / (z t-x)) t) :
    HasCoeffDerivAt (fun u => frame p x (z u) (w u))
      ((d • coeff p (z t)) * frame p x (z t) (w t)) t := by
  apply HasCoeffDerivAt.frame (aug_residue p x) hw
  simpa only [smul_sub, smul_mul_assoc, smul_smul, div_eq_mul_inv] using
    (deriv_gauge_ne p x hz hne).comp hd

private theorem gauge_letter_deriv {z} (hz : z ∈ slit p x) (hne : z ≠ x) (i) :
    HasDerivAt (fun t => gauge p x t [i])
      (if x = p i then 0 else (z - p i)⁻¹) z := by
  have d := deriv_gauge_ne p x hz hne [i]
  rw [Series.sub_apply, Series.smul_apply, Series.mul_singleton, Series.mul_singleton,
    aug_gauge p x hz, residue_singleton] at d
  split
  · next hi => simpa [coeff, hi] using d
  · next hi => simpa [coeff, hi] using d

theorem gauge_letter {z} (hz : z ∈ slit p x) (i) :
    gauge p x z [i] = Complex.log ((z - p i)/(x - p i)) := by
  let f t := Complex.log ((t - p i)/(x - p i))
  have d (t) (ht : t ∈ slit p x) :
      HasDerivAt f (if x = p i then 0 else (t - p i)⁻¹) t := by
    unfold f
    split
    · next he => simp [he]; exact hasDerivAt_const ..
    · next he =>
        convert (((hasDerivAt_id' t).sub_const (p i)).div_const (x - p i)).clog (ht i he) using 1
        have := sub_ne_zero.mpr he
        field_simp
  have df : DifferentiableOn ℂ f (slit p x) :=
    fun t ht => (d t ht).differentiableAt.differentiableWithinAt
  have h := analytic_gauge p x [i]
  refine (isOpen_slit p x).eqOn_of_deriv_eq
    (connected_slit p x).isConnected.isPreconnected h.differentiableOn df
    (fun _ hw => analytic_ext_except (x := x) (isOpen_slit p x) h.deriv
      (df.analyticOnNhd (isOpen_slit p x)).deriv
      (fun t ht hn => (gauge_letter_deriv p x ht hn i).deriv.trans (d t ht).deriv.symm) _ hw)
    (mem_slit p x) ?_ hz
  simp [f]

theorem frame_letter {z} (hz : z ∈ slit p x) (w) (i) :
    frame p x z w [i] =
      if x = p i then w else Complex.log ((z - p i)/(x - p i)) := by
  rw [frame, Series.mul_singleton, aug_gauge p x hz, gauge_letter p x hz, aug_exp,
    exp_apply_singleton, Series.smul_apply, residue_singleton]
  by_cases h : x = p i <;> simp [h]

section

open Analytic

theorem pole_transport {s : Set ℂ} (hs : IsOpen s) (f d : ℂ → ℂ)
    (hf : ∀ z ∈ s, HasDerivAt f (d z) z)
    (F : ℂ → Words ℂ α)
    (he : ∀ z ∈ s, aug (F z) = 1)
    (h : ∀ z ∈ s, HasCoeffDerivAt F ((d z • coeff p (f z)) * F z) z)
    (φ : C(s, poleDomain p)) (hφ : ∀ z, (φ z : ℂ) = f z)
    {a b : s} (γ : πpath a b) :
    F b = poleHolonomy p .top (γ.map φ) * F a := by
  classical
  let ψ (z : ℂ) := if hz : z ∈ s then φ ⟨z, hz⟩ else φ a
  let g z := (ψ z : ℂ)
  have hg z (hz : z ∈ s) : g z = f z := by simp [g, ψ, hz, hφ]
  have dg z (hz : z ∈ s) : HasDerivAt g (d z) z :=
    (hf z hz).congr_of_eventuallyEq ((hs.eventually_mem hz).mono hg)
  have an : AnalyticOnNhd ℂ g s := DifferentiableOn.analyticOnNhd
    (fun z hz => (dg z hz).differentiableAt.differentiableWithinAt) hs
  have hp z (hz : z ∈ s) : HolAt ψ z :=
    regAt_subtype.mpr (holAt_iff.mpr (an z hz))
  have hplot : plotMap hp = φ := by
    apply ContinuousMap.ext
    rintro ⟨z, hz⟩
    exact dite_eq_left hz
  rw [← hplot]
  refine horizontal_transport hp hs (poleForm p) F he ?_ γ
  intro z hz
  convert h z hz using 1
  rw [coeff, ← letters_smul]
  congr 2
  funext i
  rw [poleForm_eval p i (hp z hz)]
  change deriv g z / (g z - p i) = _
  rw [(dg z hz).deriv, hg _ hz, div_eq_mul_inv]

theorem gauge_transport (hx : x ∈ poleDomain p)
    {a b : slit p x} (γ : πpath a b) :
    gauge p x b = poleHolonomy p .top (γ.map (.inclusion (slit_subset p x hx))) * gauge p x a :=
  pole_transport p (isOpen_slit p x) id (fun _ => 1)
    (fun z _ => hasDerivAt_id z)
    (gauge p x) (fun _ hz => aug_gauge p x hz)
    (fun _ hz => by rw [one_smul]; exact deriv_gauge p x hx hz)
    _ (fun _ => rfl) γ

end

end OAI.NumberTheory.Transcendence.Curves.Tangent

namespace OAI.NumberTheory.Transcendence.Curves

/-- Finite endpoint with nonzero tangent; tangent ignored on the ordinary locus. -/
abbrev Endpoint (k : Type*) [Field k] := k × kˣ

namespace Endpoint

variable {k k' : Type*} [Field k] [Field k']

open Classical in
def gap (x : Endpoint k) (a : k) : k :=
  if x.1 = a then x.2 else x.1 - a

theorem gap_eq (x : Endpoint k) : gap x x.1 = x.2 := by simp [gap]

theorem gap_ne (x : Endpoint k) {a : k} (h : x.1 ≠ a) :
    gap x a = x.1 - a := ite_eq_right h

theorem gap_nonzero (x : Endpoint k) (a : k) : gap x a ≠ 0 := by
  unfold gap
  split
  · exact x.2.ne_zero
  · exact sub_ne_zero.mpr ‹_›

def map (σ : k →+* k') (x : Endpoint k) : Endpoint k' :=
  (σ x.1, Units.map σ.toMonoidHom x.2)

@[simp] theorem fst_map (σ : k →+* k') (x : Endpoint k) :
    (map σ x).1 = σ x.1 := rfl

@[simp] theorem snd_map (σ : k →+* k') (x : Endpoint k) :
    ((map σ x).2 : k') = σ x.2 := rfl

theorem gap_map (σ : k →+* k') (x : Endpoint k) (a : k) :
    gap (map σ x) (σ a) = σ (gap x a) := by
  by_cases h : x.1 = a
  · subst a; rw [gap_eq x]; simpa using gap_eq (map σ x)
  · rw [gap_ne _ (by exact σ.injective.ne h), gap_ne _ h]; simp

end Endpoint

namespace Tangent

open Set Series

variable {α : Type} (p : α ↪ ℂ) (x : Endpoint ℂ)

/-- An ordinary point of comparison with the endpoint, in the slit domain.
At a pole endpoint we use a logarithmic coordinate `w`. -/
structure Anchor where
  z : poleDomain p
  w : ℂ
  slit_mem : (z : ℂ) ∈ slit p x.1
  log_eq : x.1 ∈ poleDomain p ∨ (z : ℂ) - x.1 = Complex.exp w * x.2

def Anchor.ordinary (hx : x.1 ∈ poleDomain p) : Anchor p x :=
  ⟨⟨_, hx⟩, 0, mem_slit p x.1, .inl hx⟩

def Anchor.ofLog (z w : ℂ)
    (hz : z ∈ slit p x.1) (he : z - x.1 = Complex.exp w * x.2) :
    Anchor p x :=
  ⟨⟨z, ordinary_of_slit p x.1 hz (sub_ne_zero.mp (by rw [he]; simp))⟩, w, hz, .inr he⟩

def ray (w : ℂ) := x.1 + Complex.exp w * x.2

theorem ray_sub (w : ℂ) : ray x w - x.1 = Complex.exp w * x.2 := by simp [ray]

theorem ray_ne (w : ℂ) : ray x w ≠ x.1 :=
  sub_ne_zero.mp (by rw [ray_sub]; simp)

@[fun_prop] theorem continuous_ray : Continuous (ray x) := by unfold ray; fun_prop

theorem deriv_ray (w) : HasDerivAt (ray x) (Complex.exp w * x.2) w :=
  ((Complex.hasDerivAt_exp w).mul_const _).const_add _

def logDomain : Set ℂ := ray x ⁻¹' slit p x.1

def rayMap : C(logDomain p x, poleDomain p) where
  toFun w := ⟨ray x w, ordinary_of_slit p x.1 w.prop (ray_ne x w)⟩
  continuous_toFun := by fun_prop

theorem mem_logDomain_shift {w : ℂ} (hw : w ∈ logDomain p x)
    {r : ℝ} (hr : r ≤ 0) :
    w + r ∈ logDomain p x := by
  have h1 : Real.exp r ≤ 1 := Real.exp_le_one_iff.mpr hr
  have h := starConvex_slit p x.1 (show ray x w ∈ slit p x.1 from hw)
    (sub_nonneg.mpr h1) (Real.exp_pos r).le (sub_add_cancel _ _)
  have he : (1 - Real.exp r) • x.1 + Real.exp r • ray x w = ray x (w + r) := by
    simp [ray, Complex.real_smul, Complex.exp_add]
    ring
  rwa [he] at h

variable [Finite α]

theorem isOpen_logDomain : IsOpen (logDomain p x) :=
  (isOpen_slit p x.1).preimage (continuous_ray x)

theorem connected_logDomain : IsPathConnected (logDomain p x) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_slit p x.1) _ (mem_slit p x.1)
  have hp : 0 < ‖(x.2 : ℂ)‖ := norm_pos_iff.mpr x.2.ne_zero
  let R := Real.log (ε/‖(x.2 : ℂ)‖)
  let s := {w : ℂ | w.re < R}
  have hs : s ⊆ logDomain p x := by
    intro w hw
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, ray_sub, norm_mul, Complex.norm_exp, ← lt_div_iff₀ hp]
    exact (Real.lt_log_iff_exp_lt (by positivity)).mp hw
  have hc : Convex ℝ s := convex_halfSpace_lt Complex.reCLM.isLinear R
  have h0 : ((R : ℂ)-1) ∈ s := by simp [s]
  refine ⟨_, hs h0, fun w hw => ?_⟩
  let a := min (R-w.re-1) 0
  have ha : w+a ∈ s := by
    change (w + (a : ℂ)).re < R
    rw [Complex.add_re, Complex.ofReal_re]
    linarith [show a ≤ R-w.re-1 from min_le_left _ _]
  refine (((hc.isPathConnected ⟨_, h0⟩).joinedIn _ h0 _ ha).mono hs).trans ?_
  have hj : JoinedIn (Iic (0 : ℝ)) a 0 :=
    ((convex_Iic 0).isPathConnected ⟨_, le_refl _⟩).joinedIn _ (min_le_right _ _) _ (le_refl (0:ℝ))
  have h := hj.map (f := fun t => w + t) (by fun_prop)
  rw [Complex.ofReal_zero, add_zero] at h
  exact h.mono (image_subset_iff.mpr (fun _ ht => mem_logDomain_shift p x hw ht))

theorem ray_transport {a b : logDomain p x} (γ : πpath a b) :
    frame p x.1 (ray x b) b =
      poleHolonomy p .top (γ.map (rayMap p x)) * frame p x.1 (ray x a) a :=
  pole_transport p (isOpen_logDomain p x) (ray x) (fun z => Complex.exp z * x.2)
    (fun z _ => deriv_ray x z) (fun w => frame p x.1 (ray x w) w)
    (fun z hz => aug_frame p x.1 hz z)
    (fun z hz => deriv_frame p x.1 (z := ray x) (t := z) (w := id)
      hz (ray_ne x z) (deriv_ray x z) (by
      rw [ray_sub, div_self (by simp)]
      exact hasDerivAt_id z))
    (rayMap p x) (fun _ => rfl) γ

instance : Nonempty (Anchor p x) := by
  obtain ⟨w, hw⟩ := (connected_logDomain p x).nonempty
  exact ⟨Anchor.ofLog p x _ _ hw (ray_sub x w)⟩

namespace Anchor

variable {p x}

def hol (a : Anchor p x) : Words ℂ α := frame p x.1 a.z a.w

@[simp] theorem aug_hol (a : Anchor p x) : aug a.hol = 1 :=
  aug_frame p x.1 a.slit_mem _

theorem unit (a : Anchor p x) : IsUnit a.hol :=
  Series.isUnit_iff.mpr (by simp)

@[simp] theorem hol_ordinary (hx : x.1 ∈ poleDomain p) :
    (ordinary p x hx).hol = 1 := by
  simp [hol, frame_eq_gauge p x.1 hx, ordinary]

theorem exp_single (a : Anchor p x) (i) :
    Complex.exp (a.hol [i]) = ((a.z : ℂ) - p i) / Endpoint.gap x (p i) := by
  rw [hol, frame_letter p x.1 a.slit_mem]
  split
  · next hi =>
      have he := a.log_eq.resolve_left (fun h => h ⟨i, hi.symm⟩)
      rw [← hi, Endpoint.gap_eq, he, mul_div_cancel_right₀ _ x.2.ne_zero]
  · next hi =>
      rw [Endpoint.gap_ne x hi, Complex.exp_log (Complex.slitPlane_ne_zero (a.slit_mem i hi))]

theorem transport (a b : Anchor p x) :
    ∃ γ : πpath a.z b.z, b.hol = poleHolonomy p .top γ * a.hol := by
  by_cases hx : x.1 ∈ poleDomain p
  · have := isPathConnected_iff_pathConnectedSpace.mp (connected_slit p x.1)
    let t (a : Anchor p x) : slit p x.1 := ⟨a.z, a.slit_mem⟩
    let γ : πpath (t a) (t b) := .mk (PathConnectedSpace.somePath _ _)
    refine ⟨γ.map (.inclusion (slit_subset p x.1 hx)), ?_⟩
    simp only [hol, frame_eq_gauge p x.1 hx]
    exact gauge_transport p x.1 hx γ
  · have := isPathConnected_iff_pathConnectedSpace.mp (connected_logDomain p x)
    have he (a : Anchor p x) : (a.z : ℂ) = ray x a.w :=
      by rw [ray, ← a.log_eq.resolve_left hx, add_sub_cancel]
    let t (a : Anchor p x) : logDomain p x :=
      ⟨a.w, show ray x a.w ∈ slit p x.1 by rw [← he]; exact a.slit_mem⟩
    let γ : πpath (t a) (t b) := .mk (PathConnectedSpace.somePath _ _)
    simp only [hol]
    rw [he, he]
    have he' (a : Anchor p x) : a.z = rayMap p x (t a) := Subtype.ext (he a)
    rw [he', he']
    exact ⟨_, ray_transport p x γ⟩

end Anchor

end Tangent
end OAI.NumberTheory.Transcendence.Curves
