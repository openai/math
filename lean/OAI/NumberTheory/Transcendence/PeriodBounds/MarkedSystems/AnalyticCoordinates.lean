module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.RingDefs
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodSystem
public import Mathlib.RingTheory.RingHom.Etale
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
import OAI.NumberTheory.Transcendence.IteratedPeriods.DiskDetection
import OAI.NumberTheory.Transcendence.Geo.An.Smooth
import OAI.NumberTheory.Transcendence.Geo.An.SolEquiv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.RingTheory.Etale.Field

/-!
# Analytic coordinates and tangents on marking spaces

A glass is a map into the mark space, germ-analytic at a specified point.
A portal is an analytic parametrization by (some given tuple of)
regular functions, giving all marks near a given one.
Tangents are tested by plots. In portal coordinates this gives
precisely the ordinary analytic tangent space.

For *Grothendieck–André and Mumford–Tate* GeometricPeriods and *Arithmetic estimates*. Uses/adapts project throughout, e.g.
Portrait disks and disk detection, Geo.An and Geo.Smooth.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open Filter _root_.Topology Function KaehlerDifferential

variable {H J : Hall}
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {ι : Type}

@[expose] public section

/-- Algebraic tangent. -/
abbrev Tang (s : H.Mark) := Ω[H.A⁄ℚ] →ₛₗ[H.eval s] ℂ

lemma Tang.ext {s : H.Mark} {u v : Tang s} (h : ∀ a, u (D ℚ H.A a) = v (D ℚ H.A a)) :
    u = v :=
  LinearMap.ext_on_range (span_range_derivation ℚ H.A) h

/-- Tuple of test coordinates on a marking space. -/
def view (t : ι → H.A) (s : H.Mark) (i : ι) : ℂ := H.eval s (t i)

@[fun_prop]
lemma continuous_view (t : ι → H.A) : Continuous (view t) :=
  continuous_pi fun _ => (Sol.continuous_apply _).comp H.loc.continuous

/-- Algebraic derivative of a tuple. -/
def dview (t : ι → H.A) (s : H.Mark) : Tang s →ₗ[ℂ] (ι → ℂ) where
  toFun u i := u (D ℚ H.A (t i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma dview_apply (t : ι → H.A) (s : H.Mark) (u : Tang s) (i : ι) :
    dview t s u i = u (D ℚ H.A (t i)) := rfl

/-- A holomorphic germ into a marking space. -/
structure Glass (g : E → H.Mark) (x : E) : Prop where
  cont : ContinuousAt g x
  hol (a : H.A) : AnalyticAt ℂ (fun y => H.eval (g y) a) x

/-- Portal for given coordinates, centered at a given parameter. -/
structure Portal [Fintype ι] (t : ι → H.A) (p : (ι → ℂ) → H.Mark) (x : ι → ℂ) : Prop where
  glass : Glass p x
  source : ∀ᶠ y in 𝓝 x, view t (p y) = y
  target : ∀ᶠ s in 𝓝 (p x), p (view t s) = s

/-- Étale coordinates via the differential basis criterion. -/
def Etched (t : ι → H.A) : Prop :=
  ∃ b : Module.Basis ι H.A Ω[H.A⁄ℚ], ∀ i, b i = D ℚ H.A (t i)

lemma Plot.glass (g : Plot H) : Glass g.pt 0 := ⟨g.cont, g.hol⟩

variable {g : E → H.Mark} {x : E}

lemma Glass.comp {f : F → E} {y : F} (h : Glass g (f y))
    (hf : AnalyticAt ℂ f y) : Glass (g ∘ f) y where
  cont := h.cont.comp hf.continuousAt
  hol a := (h.hol a).comp hf

lemma Glass.comp_of_eq (h : Glass g x) {f : F → E} {y : F}
    (hf : AnalyticAt ℂ f y) (e : f y = x) : Glass (g ∘ f) y :=
  Glass.comp (e.symm ▸ h) hf

lemma Glass.congr (h : Glass g x) {g' : E → H.Mark} (e : g =ᶠ[𝓝 x] g') : Glass g' x where
  cont := h.cont.congr e
  hol a := (h.hol a).congr <| e.fun_comp (fun s => H.eval s a)

lemma Glass.pass (h : Glass g x) (f : Pass H J) : Glass (f.lift ∘ g) x where
  cont := f.lift.continuous.continuousAt.comp h.cont
  hol a := by
    simp_rw [Function.comp_apply, f.eval_lift]
    exact h.hol _

lemma Glass.views [Fintype ι] (h : Glass g x) (t : ι → H.A) :
    AnalyticAt ℂ (view t ∘ g) x :=
  (contDiffAt_pi.mpr fun _ => (h.hol _).contDiffAt).analyticAt

end

/-! ## Plot detection -/

public def Plot.hitAt (g : Plot H) {s : H.Mark} (e : g.pt 0 = s) : Tang s :=
  e ▸ g.hit

public lemma Plot.hitAt_apply (g : Plot H) {s : H.Mark} (e : g.pt 0 = s) (ξ : Ω[H.A⁄ℚ]) :
    g.hitAt e ξ = g.hit ξ := by
  subst s; rfl

public theorem Glass.exists_lift (f : E → H.Pt) (x : E)
    (hf : ∀ a : H.A, AnalyticAt ℂ (fun y => f y a) x)
    (s : H.Mark) (e : H.loc s = f x) :
    ∃ g : E → H.Mark, Glass g x ∧ g x = s ∧ ∀ᶠ y in 𝓝 x, H.loc (g y) = f y := by
  have h := H.covering.isLocalHomeomorph
  let L := h.localInverseAt s
  have hx : f x ∈ L.source := e ▸ h.apply_self_mem_localInverseAt_source
  have hc : ContinuousAt f x :=
    Sol.isEmbedding.continuousAt_iff.mpr (continuousAt_pi.mpr fun a => (hf a).continuousAt)
  have he := (hc.eventually (L.open_source.mem_nhds hx)).mono fun _ hy =>
    h.apply_localInverseAt_of_mem hy
  refine ⟨L ∘ f, ⟨(L.continuousAt hx).comp hc, fun a => (hf a).congr ?_⟩,
    (congrArg L e.symm).trans h.localInverseAt_apply_self, he⟩
  exact he.mono fun _ hy => congrArg (fun p : H.Pt => p a) hy.symm

private lemma dE (H : Hall) (a : H.E) : D ℚ H.A (algebraMap H.E H.A a) = 0 := by
  have : Algebra.FormallyUnramified ℚ H.E := .of_isSeparable ..
  rw [← forms_D, Subsingleton.elim (D ℚ H.E a) 0, map_zero]

open OAI.NumberTheory.Transcendence.IteratedPeriods in
public theorem Tang.exists_plot {s : H.Mark} (u : Tang s) :
    ∃ g : Plot H, g.pt 0 = s ∧ ∀ ξ, g.hit ξ = u ξ := by
  let x := Sol.equivAlgHom (H.loc s)
  let v : PointTangent x := .mk (fun a => u (D ℚ H.A a))
    (by simp) (fun a b => by simp [Derivation.leibniz, LinearMap.map_smulₛₗ]; rfl)
    (fun a => by rw [dE, map_zero])
  obtain ⟨d, hx, hv⟩ := exists_analyticDisk x v
  obtain ⟨f, hf, hs, he⟩ := Glass.exists_lift
    (fun z => Sol.equivAlgHom.symm (d.point z)) 0 d.analytic s (by rw [hx]; rfl)
  let g : Plot H := ⟨f, hf.cont, hf.hol⟩
  have eq : g.hitAt hs = u := by
    apply Tang.ext
    intro a
    rw [Plot.hitAt_apply]
    exact ((g.der a).unique ((d.hasDerivAt_velocity a).congr_of_eventuallyEq
      (he.mono fun _ hy => congrArg (fun p : H.Pt => p a) hy))).trans (hv a)
  exact ⟨g, hs, fun ξ => by rw [← g.hitAt_apply hs, eq]⟩

/-! ## Coordinates -/

open AlgebraicGeometry

private theorem exists_algebraic_chart
    {R A : Type} [CommRing R] [CommRing A] (f : R →+* A) (a : Sp A)
    (h : (Sp.map f).SmoothAt a) :
    ∃ (n : ℕ) (t : Fin n → A), (Sp.map f).Chart a (fun i => Sp.raw (t i) a) := by
  let p := Sp.map f
  have un : (p.mapOs a).UnramCoord ((Sp A).ptOs a).toRingHom := by
    have hu := (RingHom.unramCoord_id f).postcomp (Sp.formallyEtale_ptOs a).formallyUnramified
    suffices (p.pt ((Sp A).ptOs a)).toRingHom.UnramCoord ((Sp A).ptOs a).toRingHom by
      rw [Sp.toRingHom_pt_ptOs] at this
      exact this.of_precomp
    rw [show p = Sp.map f from rfl, Sp.map_pt, Sp.toRingHom_pt]
    exact hu
  obtain ⟨t, ht⟩ := un.exists_chart h.formal h.fpAt.essFiniteType
  exact ⟨_, t, ⟨h.fpAt, ht⟩⟩

open Analytic

local instance instPlots : Plots H.Mark := Plots.induced H.loc

-- Like the period system base geometry argument, port this small lemma from
-- Geo.RET.Trace to avoid the import cone.
private lemma induce {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [Plots X] {p : S → X} (hp : IsLocalHomeomorph p) (e : S) :
    letI := Plots.induced p; HolIsoAt p e := by
  obtain ⟨f, he, rfl⟩ := hp e
  have hr : f ∘ f.symm =ᶠ[𝓝 (f e)] id :=
    (f.open_target.eventually_mem (f.map_source he)).mono fun _ => f.right_inv
  let := Plots.induced f
  refine ⟨regAt_induced _ hp.continuous, f.symm, ?_,
    (f.open_source.eventually_mem he).mono fun _ => f.left_inv, hr⟩
  refine regAt_induced_of_comp f ?_ (regAt_id.congr hr.symm)
  exact (f.open_target.eventually_mem (f.map_source he)).mono fun _ => f.symm.continuousAt

private lemma iso_loc (s : H.Mark) : HolIsoAt H.loc s :=
  induce H.covering.isLocalHomeomorph s

private abbrev toPt (s : H.Mark) := Sol.ptHomeo _ _ (H.loc s)

private lemma iso_pt (s : H.Mark) : HolIsoAt toPt s := by
  let a := H.loc s
  have h : HolIsoAt (Sol.ptHomeo _ _) a := ⟨Sol.regAt_ptHomeo _,
    (Sol.ptHomeo _ _).symm, Sol.regAt_ptHomeo_symm _,
    Eventually.of_forall (Sol.ptHomeo _ _).left_inv,
    Eventually.of_forall (Sol.ptHomeo _ _).right_inv⟩
  exact h.comp (iso_loc s)

private lemma iso_view [Fintype ι] (s : H.Mark) (t : ι → H.A)
    (ht : (Sp.map (algebraMap H.E H.A)).Chart (toPt s).1.support
      (fun i => Sp.raw (t i) (toPt s).1.support)) :
    HolIsoAt (view t) s := by
  refine ((ht.holIsoAt_an (x := toPt s) (fun i => Sp.raw (t i))
    (fun _ => Sp.regAt_raw ..)).comp (iso_pt s)).congr ?_
  refine Eventually.of_forall fun z => funext fun i => ?_
  change (toPt z).1.eval _ = _
  rw [Sp.eval_raw, toPt, Sol.ptHomeo_apply_val, Sol.toRingHom_pt]
  rfl

private lemma coord (s : H.Mark) :
    ∃ (n : ℕ) (t : Fin n → H.A), HolIsoAt (view t) s := by
  have : Smooth (Sp.map (algebraMap H.E H.A)) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr inferInstance)
  obtain ⟨n,t,h⟩ := exists_algebraic_chart (algebraMap H.E H.A) (toPt s).1.support
    (Scheme.Hom.smoothAt _ _)
  exact ⟨n,t,iso_view s t h⟩

private lemma of_hol [Fintype ι] {p : (ι → ℂ) → H.Mark} {x}
    (h : HolAt p x) : Glass p x :=
  ⟨h.continuousAt, fun _ =>
    ((Sol.regAt_apply _ _).comp ((iso_loc _).holAt.comp h)).analyticAt⟩

private lemma through [Fintype ι] {s : H.Mark} {t : ι → H.A}
    (ht : HolIsoAt (view t) s) :
    ∃ p, Portal t p (view t s) ∧ p (view t s) = s := by
  obtain ⟨p,h,a,b⟩ := ht.exists_inverse
  have e : _ := a.self_of_nhds
  change p (view t s) = s at e
  exact ⟨p, ⟨of_hol h, b, by rw [e]; exact a⟩, e⟩

public theorem exists_portal (s : H.Mark) :
    ∃ (n : ℕ) (t : Fin n → H.A) (p : _), Portal t p (view t s) ∧ p (view t s) = s := by
  obtain ⟨n,t,h⟩ := coord s
  exact ⟨n,t,through h⟩

public theorem Glass.eventually {g : E → H.Mark} {x} (h : Glass g x) :
    ∀ᶠ y in 𝓝 x, Glass g y := by
  obtain ⟨n,t,ht⟩ := coord (g x)
  obtain ⟨p,hp,e,-⟩ := ht.exists_inverse
  have eq : p ∘ view t ∘ g =ᶠ[𝓝 x] g := e.comp_tendsto h.cont
  filter_upwards [eventually_eventually_nhds.mpr eq,
    (h.views t).eventually_analyticAt,
    (h.views t).continuousAt.tendsto.eventually hp.eventually] with z he ha hp
  exact ((of_hol hp).comp ha).congr he

public lemma etched_iff (t : ι → H.A) :
    Etched t ↔ (algebraMap H.E H.A).FormalChart t := by
  have ei : Algebra.FormallyEtale ℚ H.E := .of_isSeparable ..
  have e := RingHom.formallyEtale_algebraMap.mpr ei
  rw [show (algebraMap H.E H.A).FormalChart t ↔
    ((algebraMap H.E H.A).comp (algebraMap ℚ H.E)).FormalChart t from
    ⟨fun h => h.precomp e, fun h => h.of_precomp e.formallyUnramified⟩,
    ← IsScalarTower.algebraMap_eq]
  exact ⟨fun ⟨b,h⟩ => .of_basis (Algebra.FormallySmooth.comp ℚ H.E H.A) b h,
    fun h => ⟨_, h.basis_apply⟩⟩

public lemma Etched.exists_portal [Fintype ι] {t : ι → H.A} (h : Etched t) (s : H.Mark) :
    ∃ p, Portal t p (view t s) ∧ p (view t s) = s :=
  through (iso_view _ _ (Sp.chart_map (RingHom.finitePresentation_algebraMap.mpr inferInstance)
    ((etched_iff _).mp h) _))

/-! ## PointTangent calculations -/

public section

namespace Glass

variable {g : E → H.Mark} {x : E}

/-- Slice in a given direction. -/
@[expose] def slice (h : Glass g x) (v : E) : Plot H :=
  let hh : Glass (fun z : ℂ => g (x + z • v)) 0 :=
    h.comp_of_eq (analyticAt_const.add (analyticAt_id.smul analyticAt_const)) (by simp)
  ⟨_, hh.cont, hh.hol⟩

@[simp] lemma slice_zero (h : Glass g x) (v : E) : (h.slice v).pt 0 = g x := by simp [slice]

lemma slice_deriv (h : Glass g x) (v : E)
    {k : H.Mark → F} (hk : DifferentiableAt ℂ (k ∘ g) x) :
    HasDerivAt (k ∘ (h.slice v).pt) (fderiv ℂ (k ∘ g) x v) 0 := by
  have d : HasDerivAt (fun z : ℂ => x + z • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℂ)).smul_const v).const_add x
  exact hk.hasFDerivAt.comp_hasDerivAt_of_eq 0 d (by simp)

lemma slice_hit (h : Glass g x) (v : E) (a : H.A) :
    (h.slice v).hit (D ℚ H.A a) = fderiv ℂ (fun y => H.eval (g y) a) x v :=
  ((h.slice v).der a).unique
    (h.slice_deriv v (k := fun s => H.eval s a) (h.hol a).differentiableAt)

/-- Differential at x as map to tangent space at s = g x. -/
def tangentAt (h : Glass g x) {s : H.Mark} (e : g x = s) : E →ₗ[ℂ] Tang s where
  toFun v := (h.slice v).hitAt ((h.slice_zero v).trans e)
  map_add' v w := Tang.ext fun a => by simp [Plot.hitAt_apply, slice_hit]
  map_smul' z v := Tang.ext fun a => by simp [Plot.hitAt_apply, slice_hit]

lemma tangentAt_apply (h : Glass g x) {s : H.Mark} (e : g x = s) (v : E) (ξ : Ω[H.A⁄ℚ]) :
    h.tangentAt e v ξ = (h.slice v).hit ξ :=
  Plot.hitAt_apply ..

lemma tangentAt_D (h : Glass g x) {s : H.Mark} (e : g x = s) (v : E) (a : H.A) :
    h.tangentAt e v (D ℚ H.A a) = fderiv ℂ (fun y => H.eval (g y) a) x v :=
  (h.tangentAt_apply ..).trans (h.slice_hit ..)

end Glass

lemma Plot.view_deriv (t : ι → H.A) (g : Plot H) {s : H.Mark} (u : Tang s)
    (h : ∀ ξ, g.hit ξ = u ξ) :
    HasDerivAt (view t ∘ g.pt) (dview t s u) 0 :=
  hasDerivAt_pi.mpr fun i => by
    rw [dview_apply, ← h]
    exact g.der _

variable [Fintype ι]

lemma Glass.fderiv_views {g : E → H.Mark} {x : E}
    (h : Glass g x) (t : ι → H.A) {s : H.Mark} (e : g x = s) (v : E) :
    fderiv ℂ (view t ∘ g) x v = dview t s (h.tangentAt e v) :=
  (h.slice_deriv v (h.views t).differentiableAt).unique
    ((h.slice v).view_deriv _ _ fun _ => (h.tangentAt_apply ..).symm)

namespace Portal

variable {t : ι → H.A} {p : (ι → ℂ) → H.Mark} {x : ι → ℂ}

lemma center (c : Portal t p x) : view t (p x) = x :=
  c.source.self_of_nhds

lemma eventually (c : Portal t p x) : ∀ᶠ y in 𝓝 x, Portal t p y := by
  filter_upwards [c.glass.eventually, eventually_eventually_nhds.mpr c.source,
    c.glass.cont.tendsto.eventually (eventually_eventually_nhds.mpr c.target)]
    with _ hg hs ht
  exact ⟨hg, hs, ht⟩

lemma tangentAt_dview (c : Portal t p x) {s} (e : p x = s) (u : Tang s) :
    c.glass.tangentAt e (dview t s u) = u := by
  subst s
  obtain ⟨g, hg, hu⟩ := u.exists_plot
  apply Tang.ext
  intro a
  rw [Glass.tangentAt_D]
  have d := (c.glass.hol a).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (g.view_deriv t u hu) (by rw [Function.comp_apply, hg, c.center])
  have hm := g.cont.tendsto
  rw [hg] at hm
  rw [← hu]
  exact d.unique ((g.der a).congr_of_eventuallyEq <| (hm.eventually c.target).mono
    fun _ h => congrArg (fun s => H.eval s a) h)

lemma dview_tangentAt (c : Portal t p x) {s} (e : p x = s) (v) :
    dview t s (c.glass.tangentAt e v) = v := by
  have he : view t ∘ p =ᶠ[𝓝 x] id := c.source
  rw [← Glass.fderiv_views, he.fderiv_eq, fderiv_id]
  rfl

lemma bijective_dview (c : Portal t p x) {s} (e : p x = s) :
    Bijective (dview t s) :=
  ⟨LeftInverse.injective (c.tangentAt_dview e),
    RightInverse.surjective (c.dview_tangentAt e)⟩

lemma bijective_tangentAt (c : Portal t p x) {s} (e : p x = s) :
    Bijective (c.glass.tangentAt e) :=
  ⟨LeftInverse.injective (c.dview_tangentAt e),
    RightInverse.surjective (c.tangentAt_dview e)⟩

end Portal

theorem Tang.finiteDimensional (s : H.Mark) : FiniteDimensional ℂ (Tang s) := by
  obtain ⟨_,_,_,c,e⟩ := exists_portal s
  exact FiniteDimensional.of_injective _ (c.bijective_dview e).1

/-! ## Semantics -/

theorem Portal.glass_iff {t : ι → H.A} {p : (ι → ℂ) → H.Mark} {x}
    (c : Portal t p x) {g : E → H.Mark} {y} (e : p x = g y) :
    Glass g y ↔ ContinuousAt g y ∧ AnalyticAt ℂ (view t ∘ g) y := by
  refine ⟨fun h => ⟨h.cont, h.views _⟩, fun ⟨hc,h⟩ => ?_⟩
  have ht := hc.tendsto
  rw [← e] at ht
  exact (c.glass.comp_of_eq h (by rw [comp_apply, ← e, c.center])).congr
    (ht.eventually c.target)

/-- In particular no difference for the tangent convention (semilinear
functionals to ℂ at the point). -/
theorem absolute_forms (H : Hall) :
    ∃ e : Ω[H.A⁄ℚ] ≃ₗ[H.A] Ω[H.A⁄H.E], ∀ a,
      e (D ℚ H.A a) = D H.E H.A a := by
  -- As in Curves.Scheme.Smooth.change_left.
  have : Algebra.FormallyUnramified ℚ H.E := .of_isSeparable _ _
  have i : Injective (KaehlerDifferential.map ℚ H.E H.A H.A) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y,rfl⟩ := (exact_mapBaseChange_map ℚ H.E H.A x).mp hx
    rw [show y = 0 from Subsingleton.elim .., map_zero]
  refine ⟨LinearEquiv.ofBijective _ ⟨i, map_surjective ℚ H.E H.A⟩, fun a => ?_⟩
  exact map_D ℚ H.E H.A H.A a

open MvPolynomial in
theorem etched_iff_etale (t : ι → H.A) :
    Etched t ↔ (eval₂Hom (algebraMap H.E H.A) t).Etale := by
  -- Cf. Geo.Smooth.Affine.etale_map_eval₂.
  rw [etched_iff, RingHom.FormalChart]
  let f := eval₂Hom (algebraMap H.E H.A) t
  let g := algebraMap H.E (MvPolynomial ι H.E)
  refine ⟨fun h => ?_, fun h => h.formallyEtale⟩
  have eq : f.comp g = algebraMap H.E H.A := RingHom.ext fun a => eval₂Hom_C _ _ _
  have fp : (f.comp g).FinitePresentation := by
    rw [eq]
    exact RingHom.finitePresentation_algebraMap.mpr inferInstance
  let := f.toAlgebra
  exact Algebra.Etale.mk h (fp.of_comp_finiteType _ (RingHom.finiteType_algebraMap.mpr inferInstance))

end

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
