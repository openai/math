module

public import OAI.NumberTheory.Transcendence.SemialgebraicVolume.BoxIntegrals
import OAI.NumberTheory.Transcendence.Geo.Analytic.SCV
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Real boxes

Restriction to the real domain, and taking real and imaginary parts.
See also `OAI.NumberTheory.Transcendence.Shared.Complexification` for
existence of complex analytic extensions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.SemialgebraicVolume

open Set Filter Topology Geo
open scoped ComplexConjugate

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {x : ι → ℝ} {f g : (ι → ℝ) → ℝ} {F : (ι → ℂ) → ℂ}

def cplxL : (ι → ℝ) →L[ℝ] (ι → ℂ) where
  toFun := cplx
  cont := continuous_cplx
  map_add' a b := funext fun i ↦ Complex.ofReal_add _ _
  map_smul' a b := by ext1; simp [cplx, Complex.real_smul]

lemma analyticAt_cplx : AnalyticAt ℝ cplx x := (cplxL (ι := ι)).analyticAt x

omit [Fintype ι] in
lemma sa_cplx {k : Set ℝ} : SA k (cplx (ι := ι)) := by
  unfold cplx
  sadef

lemma analyticAt_of_cplx (h : AnalyticAt ℂ F (cplx x))
    (e : ∀ᶠ y in 𝓝 x, F (cplx y) = (f y : ℂ)) : AnalyticAt ℝ f x := by
  apply ((Complex.reCLM.analyticAt _).comp (h.restrictScalars.comp analyticAt_cplx)).congr
  exact e.mono fun _ he ↦ congrArg Complex.re he

lemma fderiv_cplx (h : AnalyticAt ℂ F (cplx x))
    (e : ∀ᶠ y in 𝓝 x, F (cplx y) = (f y : ℂ)) (v : ι → ℝ) :
    fderiv ℂ F (cplx x) (cplx v) = (fderiv ℝ f x v : ℂ) := by
  have d₁ := (h.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp (f := cplx) x cplxL.hasFDerivAt
  have d₂ := Complex.ofRealCLM.hasFDerivAt.comp x
    (analyticAt_of_cplx h e).differentiableAt.hasFDerivAt
  exact DFunLike.congr_fun (d₁.unique (d₂.congr_of_eventuallyEq e)) v

open Complex Metric in
/-- Analytic continuation from a real slice. Test along lines
`re z + t * im z`. -/
lemma cplx_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f g : (ι → ℂ) → E} (hf : AnalyticAt ℂ f (cplx x)) (hg : AnalyticAt ℂ g (cplx x))
    (e : ∀ᶠ y in 𝓝 x, f (cplx y) = g (cplx y)) :
    f =ᶠ[𝓝 (cplx x)] g := by
  let line (z : ι → ℂ) (t : ℂ) (i : ι) := (z i).re + (z i).im * t
  have cl : Continuous fun p : (ι → ℂ) × ℂ ↦ line p.1 p.2 := by unfold line; fun_prop
  have evan : ∀ᶠ z in 𝓝 (cplx x), ∀ t ∈ closedBall (0:ℂ) 1,
      AnalyticAt ℂ f (line z t) ∧ AnalyticAt ℂ g (line z t) := by
    refine eventually_fiber (isCompact_closedBall ..)
      (P := fun p ↦ AnalyticAt ℂ f (line p.1 p.2) ∧ AnalyticAt ℂ g (line p.1 p.2))
      fun t _ ↦ (cl.continuousAt (x := (cplx x, t))).eventually
        (p := fun w ↦ AnalyticAt ℂ f w ∧ AnalyticAt ℂ g w) ?_
    change ∀ᶠ w in 𝓝 (line (cplx x) t), _
    rw [show line (cplx x) t = cplx x by funext; simp [line, cplx]]
    exact hf.eventually_analyticAt.and hg.eventually_analyticAt
  have cr : Continuous (fun z : ι → ℂ ↦ fun i ↦ (z i).re) := by fun_prop
  filter_upwards [evan, (cr.continuousAt (x := cplx x)).eventually e.eventually_nhds]
    with z hz ez
  rw [← show line z I = z from funext fun _ ↦ re_add_im _]
  have al (t : ℂ) : AnalyticAt ℂ (line z) t :=
    analyticAt_pi_iff.mpr fun _ ↦ analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (z₀ := 0)
    (f := f ∘ line z) (g := g ∘ line z)
    (fun _ ht ↦ (hz _ ht).1.comp (al _))
    (fun _ ht ↦ (hz _ ht).2.comp (al _))
    (convex_closedBall ..).isPreconnected (by simp) ?_
    (show I ∈ _ from by simp)
  have tend : Tendsto ofReal (𝓝[≠] 0) (𝓝[≠] 0) := by
    have := (continuous_ofReal.continuousAt (x := 0)).continuousWithinAt.tendsto_nhdsWithin
      (show MapsTo ofReal ({0}ᶜ) ({0}ᶜ) from fun _ ht ↦ ofReal_ne_zero.mpr ht)
    simpa using this
  refine tend.frequently ?_
  apply Eventually.frequently
  let r (t : ℝ) (i : ι) := (z i).re + (z i).im * t
  have tr : Tendsto r (𝓝[≠] 0) (𝓝 (fun i ↦ (z i).re)) := by
    rw [← show r 0 = (fun i ↦ (z i).re) by funext; simp [r]]
    exact (show Continuous r by unfold r; fun_prop).continuousAt.mono_left nhdsWithin_le_nhds
  filter_upwards [tr.eventually ez] with t ht
  change f (line z t) = g (line z t)
  rwa [← show cplx (r t) = line z t by funext; simp [line, cplx, r]]

/-! ## Reflection -/

omit [Fintype ι] in
lemma star_cplx (x : ι → ℝ) : star (cplx x) = cplx x := by
  funext i
  exact Complex.conj_ofReal _

omit [Fintype ι] in
lemma star_ccube {z : ι → ℂ} (h : z ∈ ccube ι) : star z = z := by
  obtain ⟨_, _, rfl⟩ := h
  exact star_cplx _

lemma quad_conj (f : (ι → ℂ) → ℂ) :
    quad (fun t ↦ conj (f t)) = conj (quad f) :=
  integral_conj

lemma Rep.reflect {s s' : Set (ι → ℂ)} {G : (ι → ℂ) × (κ → ℂ) → ℂ}
    (h : Rep s F G) (m : MapsTo star s' s) :
    Rep s' (fun z ↦ conj (F (star z))) (fun p ↦ conj (G (star p))) := by
  refine ⟨(h.1.comp ?_).conj, ?_, ?_⟩
  · change SA ∅ (fun p : (ι → ℂ) × (κ → ℂ) ↦
      ((fun i ↦ conj (p.1 i)), (fun j ↦ conj (p.2 j))))
    sadef
  · intro p hp
    refine Analytic.analyticAt_iff.mpr ?_
    have haveAn : AnalyticAt ℂ G (star p) :=
      h.2.1 _ ⟨m hp.1, show star p.2 ∈ ccube κ by rw [star_ccube hp.2]; exact hp.2⟩
    filter_upwards [continuous_star.continuousAt.eventually haveAn.eventually_analyticAt]
      with q hq
    simpa only [star_star] using! hq.differentiableAt.star_star
  · refine eventually_nhdsSet_iff_forall.mpr fun z hz ↦ ?_
    filter_upwards [continuous_star.continuousAt.eventually
      (eventually_nhdsSet_iff_forall.mp h.2.2 _ (m hz))] with w e
    rw [e, ← quad_conj]
    exact quad_congr (fun t ht ↦
      show conj (G (star w, t)) = conj (G (star w, star t)) by rw [star_ccube ht])

lemma BoxOn.reflect {s s' : Set (ι → ℂ)} (h : BoxOn s F) (m : MapsTo star s' s) :
    BoxOn s' (fun z ↦ conj (F (star z))) := by
  obtain ⟨_, _, h⟩ := h
  exact (h.reflect m).boxOn

lemma BoxAt.reflect {z : ι → ℂ} (h : BoxAt (star z) F) :
    BoxAt z (fun z ↦ conj (F (star z))) :=
  h.boxOn.reflect (by rintro _ rfl; rfl)

lemma BoxAt.re (h : BoxAt (cplx x) F) :
    RBoxAt x (fun y ↦ (F (cplx y)).re) := by
  have h' : BoxAt (star (cplx x)) F := (star_cplx x).symm ▸ h
  refine ⟨_, (BoxAt.ratCast (1/2)).mul (h.add h'.reflect),
    Eventually.of_forall fun y ↦ ?_⟩
  rw [star_cplx, Complex.add_conj]
  push_cast
  ring

lemma BoxAt.im (h : BoxAt (cplx x) F) :
    RBoxAt x (fun y ↦ (F (cplx y)).im) := by
  simpa using ((BoxAt.I.neg).mul h).re

namespace RBoxAt

lemma congr (h : RBoxAt x f) (e : f =ᶠ[𝓝 x] g) : RBoxAt x g := by
  obtain ⟨_, hf, he⟩ := h
  exact ⟨_, hf, (he.and e).mono fun _ p ↦ p.1.trans (congrArg _ p.2)⟩

lemma analyticAt (h : RBoxAt x f) : AnalyticAt ℝ f x := by
  obtain ⟨_, hf, he⟩ := h
  exact analyticAt_of_cplx hf.analyticAt he

lemma eventually (h : RBoxAt x f) : ∀ᶠ y in 𝓝 x, RBoxAt y f := by
  obtain ⟨_, hf, he⟩ := h
  filter_upwards [continuous_cplx.continuousAt.eventually hf.eventually, he.eventually_nhds]
    with _ h e
  exact ⟨_, h, e⟩

lemma comp {y : κ → ℝ} {p : (κ → ℝ) → ι → ℝ} (h : RBoxAt (p y) f)
    (P : (κ → ℂ) → ι → ℂ)
    (hp : SA ∅ P) (ha : AnalyticAt ℂ P (cplx y))
    (he : ∀ᶠ z in 𝓝 y, P (cplx z) = cplx (p z)) :
    RBoxAt y (fun z ↦ f (p z)) := by
  obtain ⟨_, hf, ef⟩ := h
  refine ⟨_, hf.comp_of_eq hp ha he.self_of_nhds, ?_⟩
  have cp : ContinuousAt p y := continuousAt_pi.mpr fun i ↦
    (analyticAt_of_cplx (analyticAt_pi_iff.mp ha i)
      (f := fun z ↦ p z i) (he.mono fun _ e ↦ congrFun e i)).continuousAt
  filter_upwards [he, cp.eventually ef] with z e e'
  rw [e, e']

lemma reindex {y : κ → ℝ} (j : ι → κ) (h : RBoxAt (y ∘ j) f) :
    RBoxAt y (fun z ↦ f (z ∘ j)) :=
  h.comp (p := fun z ↦ z ∘ j) (fun z ↦ z ∘ j) (by unfold Function.comp; sadef)
    (analyticAt_pi_iff.mpr fun _ ↦ analyticAt_pi_iff.mp analyticAt_id _)
    (Eventually.of_forall fun _ ↦ rfl)

lemma proj (i : ι) : RBoxAt x (fun z ↦ z i) :=
  ⟨_, BoxAt.proj i, Eventually.of_forall fun _ ↦ rfl⟩

lemma const {c : ℝ} (hc : SA.Const ∅ c) : RBoxAt x (fun _ ↦ c) :=
  ⟨fun _ ↦ c, BoxAt.of_sa ((SA.const hc).ofReal) analyticAt_const,
    Eventually.of_forall fun _ ↦ rfl⟩

lemma zero : RBoxAt x (fun _ ↦ 0) :=
  ⟨_, BoxAt.zero, Eventually.of_forall fun _ ↦ Complex.ofReal_zero.symm⟩

lemma one : RBoxAt x (fun _ ↦ 1) :=
  ⟨_, BoxAt.one, Eventually.of_forall fun _ ↦ Complex.ofReal_one.symm⟩

lemma ratCast (q : ℚ) : RBoxAt x (fun _ ↦ q) :=
  ⟨_, BoxAt.ratCast q, Eventually.of_forall fun _ ↦ (Complex.ofReal_ratCast _).symm⟩

lemma neg (hf : RBoxAt x f) : RBoxAt x (fun z ↦ -f z) := by
  obtain ⟨_, hf, ef⟩ := hf
  refine ⟨_, hf.neg, ?_⟩
  filter_upwards [ef] with z e
  rw [e, Complex.ofReal_neg]

lemma add (hf : RBoxAt x f) (hg : RBoxAt x g) :
    RBoxAt x (fun z ↦ f z + g z) := by
  obtain ⟨_, hf, ef⟩ := hf
  obtain ⟨_, hg, eg⟩ := hg
  refine ⟨_, hf.add hg, ?_⟩
  filter_upwards [ef, eg] with z e e'
  rw [e, e', Complex.ofReal_add]

lemma mul (hf : RBoxAt x f) (hg : RBoxAt x g) :
    RBoxAt x (fun z ↦ f z * g z) := by
  obtain ⟨_, hf, ef⟩ := hf
  obtain ⟨_, hg, eg⟩ := hg
  refine ⟨_, hf.mul hg, ?_⟩
  filter_upwards [ef, eg] with z e e'
  rw [e, e', Complex.ofReal_mul]

lemma sub (hf : RBoxAt x f) (hg : RBoxAt x g) :
    RBoxAt x (fun x ↦ f x - g x) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

lemma pow (hf : RBoxAt x f) (n : ℕ) : RBoxAt x (fun x ↦ f x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using one
  | succ n ih => simpa only [pow_succ] using ih.mul hf

lemma sum {α : Type*} {t : Finset α} {f : α → (ι → ℝ) → ℝ}
    (hf : ∀ i ∈ t, RBoxAt x (f i)) :
    RBoxAt x (fun x ↦ ∑ i ∈ t, f i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero
  | @insert a t hat ih =>
    rw [Finset.forall_mem_insert] at hf
    simpa only [Finset.sum_insert hat] using hf.1.add (ih hf.2)

lemma prod {α : Type*} {t : Finset α} {f : α → (ι → ℝ) → ℝ}
    (hf : ∀ i ∈ t, RBoxAt x (f i)) :
    RBoxAt x (fun x ↦ ∏ i ∈ t, f i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using one
  | @insert a t hat ih =>
    rw [Finset.forall_mem_insert] at hf
    simpa only [Finset.prod_insert hat] using hf.1.mul (ih hf.2)

end RBoxAt

end OAI.NumberTheory.Transcendence.SemialgebraicVolume
