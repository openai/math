module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import OAI.NumberTheory.Langlands.GM.Differentiation
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Gauging by derivative tangent directions
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM

open Function Filter Topology

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma surj_open [FiniteDimensional ℝ X] {f : E →L[ℝ] X} (hf : Surjective f) :
    ∀ᶠ g : E →L[ℝ] X in 𝓝 f, Surjective g := by
  obtain ⟨b,hb⟩ := f.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  have hc : Continuous (fun g : E →L[ℝ] X => g.comp b.toContinuousLinearMap) := by
    fun_prop
  have hf : f.comp b.toContinuousLinearMap = 1 := by ext; exact DFunLike.congr_fun hb _
  filter_upwards [(Units.isOpen.preimage hc).mem_nhds (show IsUnit (f.comp _) from hf.symm ▸ isUnit_one)] with
    g (hg : IsUnit (g.comp _))
  obtain ⟨a,ha⟩ := hg.exists_right_inv
  exact fun y => ⟨b (a y), DFunLike.congr_fun ha y⟩

variable {ι : Type} [Finite ι] [CompleteSpace E]
  (f : ι → X →L[ℝ] ℝ)
  (s : Set X)
  (hs : s.Nonempty)
  (act : X → E → X)
  (ha : ContDiff ℝ 1 (uncurry act))
  (id : ∀ x, act x 0 = x)
  (stay : ∀ x ∈ s, ∀ e, act x e ∈ s)

include hs ha id stay

/-- Gauge lemma. Suppose `act` allows motion within `s`, and on
finitely many coordinates `f`, any derivative velocity (field
derivation on reals) is an infinitesimal motion. Then `s` meets
the points rational over the real algebraic numbers in those coordinates. -/
theorem gauge
    (tan : ∀ x ∈ s, ∀ d : Diff, ∃ e : E, ∀ i,
      d (f i x) = f i (fderiv ℝ (act x) 0 e)) :
    ∃ x ∈ s, ∀ i, IsAlgebraic ℚ (f i x) := by
  classical
  let := Fintype.ofFinite ι
  let J (a : Set ι) : X →L[ℝ] (a → ℝ) := .pi fun i => f i
  let L (a : Set ι) (x : X) := (J a).comp (fderiv ℝ (act x) 0)
  let choices : Set (Set ι) := {a | ∃ x ∈ s, Surjective (L a x)}
  have : choices.Nonempty :=
    ⟨∅, hs.choose, hs.choose_spec, fun _ => ⟨0, Subsingleton.elim ..⟩⟩
  obtain ⟨a,⟨x,hx,hL⟩,max⟩ := choices.toFinite.exists_maximal this
  let rat : (a → ℚ) → (a → ℝ) := Pi.map fun _ => (↑)
  have hr : DenseRange rat := DenseRange.piMap fun _ => Rat.denseRange_cast
  have cl : Continuous (L a) :=
    continuous_const.clm_comp (ha.fderiv (n := 0) contDiff_const (by simp)).continuous
  obtain ⟨y,hy,hLy,q,hq⟩ : ∃ y ∈ s, Surjective (L a y) ∧ J a y ∈ Set.range rat := by
    have cx : ContDiff ℝ 1 (act x) :=
      ha.comp (show ContDiff ℝ 1 (fun e : E => (x,e)) from by fun_prop)
    have ev : ∀ᶠ e in 𝓝 0, Surjective (L a (act x e)) := by
      exact ((cl.comp cx.continuous).continuousAt (x := 0)).eventually (surj_open (by simpa [id]))
    have df := (J a).hasStrictFDerivAt.comp 0 (cx.hasStrictFDerivAt (by simp))
    have freq : ∃ᶠ e in 𝓝 0, J a (act x e) ∈ Set.range rat := by
      change ∃ᶠ z in map (fun e => J a (act x e)) (𝓝 0), z ∈ Set.range rat
      rw [df.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hL)]
      exact mem_closure_iff_frequently.mp (hr _)
    obtain ⟨e,he,h'e⟩ := (freq.and_eventually ev).exists
    exact ⟨_, stay x hx _, h'e, he⟩
  refine ⟨y,hy,fun j => alg_of_deriv fun d => ?_⟩
  obtain ⟨e,he⟩ := tan y hy d
  have hz (i : ι) (hi : i ∈ a) : d (f i y) = 0 := by
    have eq : f i y = algebraMap ℚ ℝ (q ⟨i,hi⟩) := congrFun hq.symm ⟨i,hi⟩
    rw [eq,d.map_algebraMap]
  by_contra h
  let b := insert j a
  let j' : b := ⟨j,Set.mem_insert ..⟩
  have sub : a ⊆ b := Set.subset_insert ..
  have surj : Surjective (L b y) := by
    intro r
    obtain ⟨u,hu⟩ := hLy (fun i => r ⟨_, sub i.2⟩)
    refine ⟨u + ((r j' - L b y u j') / d (f j y)) • e, ?_⟩
    rw [map_add, map_smul]
    ext ⟨i,hi⟩
    rw [Pi.add_apply, Pi.smul_apply,
      show L b y e ⟨i,hi⟩ = d (f i y) from (he _).symm, smul_eq_mul]
    rcases hi with rfl | hi
    · rw [div_mul_cancel₀ _ h, add_sub_cancel]
    · rw [hz i hi, mul_zero, add_zero]
      exact congrFun hu ⟨i,hi⟩
  exact h (hz j (max (show b ∈ choices from ⟨_,hy,surj⟩) sub j'.2))

/-- Complex-coordinate version; supply the velocities on radial curves. -/
theorem gauge_complex (f : ι → X →L[ℝ] ℂ)
    (tan : ∀ x ∈ s, ∀ d : Diff, ∃ (e : E) (y : X),
      HasDerivAt (fun t : ℝ => act x (t • e)) y 0 ∧
      ∀ i, d.extC (f i x) = f i y) :
    ∃ x ∈ s, ∀ i, IsAlgebraic ℚ (f i x) := by
  let pr : ι ⊕ ι → X →L[ℝ] ℝ := Sum.elim
    (fun i => Complex.reCLM.comp (f i)) (fun i => Complex.imCLM.comp (f i))
  obtain ⟨x,hx,h⟩ := gauge pr s hs act ha id stay (by
    intro x hx d
    obtain ⟨e,y,dy,eq⟩ := tan x hx d
    have cx : ContDiff ℝ 1 (act x) :=
      ha.comp (show ContDiff ℝ 1 (fun e : E => (x,e)) from by fun_prop)
    have dx : HasDerivAt (fun t : ℝ => t • e) e 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const e
    have h := dy.unique (((cx.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt 0 dx)
    simp only [zero_smul] at h
    subst y
    exact ⟨e, Sum.rec (fun i => congrArg Complex.re (eq i)) (fun i => congrArg Complex.im (eq i))⟩)
  refine ⟨x,hx,fun i => ?_⟩
  have hh (j) : IsIntegral ℚ (Complex.ofReal (pr j x)) :=
    (h j).isIntegral.map (Complex.ofRealAm.restrictScalars ℚ)
  rw [← Complex.re_add_im (f i x)]
  exact ((hh (.inl i)).add ((hh (.inr i)).mul (Complex.isIntegral_I ℚ))).isAlgebraic

end OAI.NumberTheory.Langlands.GM
