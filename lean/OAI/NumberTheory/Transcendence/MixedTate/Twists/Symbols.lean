module

public import OAI.NumberTheory.Transcendence.MixedTate.Twists.MellinInput
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Integral
import OAI.NumberTheory.Transcendence.MixedTate.Modular.Detection
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! # Modular symbols as absolute periods

We use two ingredients:

* Under the Kuga–Sato comparison in weight 2, the Eichler symbol
  at a congruence matrix is the evaluation of the absolute cohomology
  class on a loop.
* Manin's Hecke trick (from `Detection`) to reduce a general symbol
  to these, with rational coefficients for rational newforms.

Thus we need no assumption such as the denominator of the cusp being
divisible by the level.
-/

@[expose] public section
noncomputable section

open scoped MatrixGroups
open UpperHalfPlane CongruenceSubgroup AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Twists.Symbols

open Elliptic Elliptic.KCover MixedTate.Modular MumfordTate.CForms.Kuga
open Analytic Betti Set

variable {M : ℕ} {T : KSModel M} (S : Space T 0)

section Line

variable (x y : ℍ)

/-- Segment in uniformizing coordinates. -/
def line (t : ℝ) : Ambient 0 := ((x:ℂ) + t * ((y:ℂ)-x),0)

def cover (t : ℝ) : KCover 0 := plot (line x y t)

lemma cover_zero : cover x y 0 = (x,0) := by simp [cover,line,plot]
lemma cover_one : cover x y 1 = (y,0) := by simp [cover,line,plot]

lemma smooth_line (t : ℝ) : SmoothAt (line x y) t := by
  rw [smoothAt_iff]
  unfold line
  exact .of_forall fun _ => (contDiffAt_const.add
    (Complex.ofRealCLM.contDiff.contDiffAt.mul contDiffAt_const)).prodMk contDiffAt_const

lemma line_deriv (t : ℝ) : HasDerivAt (line x y) ((y:ℂ)-x,0) t := by
  have h : HasDerivAt (fun t : ℝ => (x:ℂ) + t * ((y:ℂ)-x)) ((y:ℂ)-x) t := by
    simpa using (((hasDerivAt_id' t).ofReal_comp.mul_const ((y:ℂ)-x)).const_add (x:ℂ))
  exact h.prodMk (hasDerivAt_const _ _)

variable {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
include ht

lemma ambient_line : ambient (cover x y t) = line x y t := by
  have h : 0 < (line x y t).1.im := by
    simp [line]
    rcases ht.1.eq_or_lt with h|h
    · simp [← h,x.im_pos]
    · nlinarith [mul_pos h y.im_pos,
        mul_nonneg (sub_nonneg.mpr ht.2) x.im_pos.le]
  rw [ambient,cover,plot]
  dsimp only
  rw [ofComplex_apply_of_im_pos h]

lemma tests_line : Tests ⊤ plot (line x y t) := by
  rw [← ambient_line x y ht]
  exact tests_plot _

lemma smooth_cover : SmoothAt (cover x y) t :=
  (tests_line x y ht).smoothAt.comp (smooth_line x y t)

end Line

/-- The segment projected to the KS model. -/
def projected (x y : ℍ) : ℝ → S.X.pt Qc :=
  S.j.pt ∘ (T.toModel.unif ∘ cover x y)

lemma smooth_projected (x y : ℍ) :
    SmoothOn (projected S x y) (Icc (0:ℝ) 1) := fun _ ht =>
  (S.j.hom.regAt_an S.j.over _).comp
    ((T.toModel.regAt_unif _).comp (smooth_cover x y ht))

lemma integrand {f : ℍ → ℂ} {α : S.Forms} (h : S.Represents f α)
    (x y : ℍ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Ext.eval (fun _ : Fin 1 => (1:ℝ)) (α.eval (projected S x y) t) =
      (tatePeriod * f (cover x y t).1) * ((y:ℂ)-x) := by
  let β := T.toModel.unifPull (S.res α)
  have e : α.eval (projected S x y) t = β.eval (cover x y) t := by
    unfold projected β Model.unifPull Space.res
    erw [Form.eval_pullGlobal (smooth_cover x y ht),
        Form.eval_pullGlobal ((T.toModel.regAt_unif _).comp (smooth_cover x y ht))]
  have w := h.formula (cover x y t)
  rw [inCoords_apply, ambient_line x y ht] at w
  rw [e, show cover x y = plot ∘ line x y from rfl,
      β.eval_comp (tests_line x y ht) (smooth_line x y t), Ext.eval_pull, w, map_smul,
      Ext.eval_wedge, Matrix.det_fin_one, Matrix.of_apply, fderiv_apply_one_eq_deriv,
      (line_deriv x y t).deriv]
  simp [coordCov,zCov,cover]

lemma integral {f : Newform} {α : S.Forms} (h : S.Represents f α) (x y : ℍ) :
    (∫ t : ℝ in 0..1, Ext.eval (fun _ : Fin 1 => (1:ℝ)) (α.eval (projected S x y) t)) =
      f.eichler y - f.eichler x := by
  rw [intervalIntegral.integral_congr (fun t ht =>
    integrand S h x y (t := t) (by rwa [uIcc_of_le zero_le_one] at ht))]
  let F (t : ℝ) := f.eichler (line x y t).1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F)]
  · simp [F,line]
  · intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hd : HasDerivAt f.eichler (tatePeriod * f (cover x y t).1) (line x y t).1 := by
      rw [← ambient_line x y ht]
      exact EichlerTheory.assemblyStep.deriv f _
    exact hd.comp t (line_deriv x y t).fst
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    have hc : ContinuousOn (cover x y) (Icc 0 1) :=
      fun _ ht => (smooth_cover x y ht).continuousAt.continuousWithinAt
    exact (continuousOn_const.mul
      ((ModularFormClass.holo f.form).continuous.comp_continuousOn hc.fst)).mul continuousOn_const

def loop {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 M) :
    Path (projected S I (γ • I) 0) (projected S I (γ • I) 0) where
  toFun t := projected S I (γ • I) t
  continuous_toFun := continuousOn_iff_continuous_domRestrict.mp
    (fun _ ht => (smooth_projected S _ _ ht).continuousAt.continuousWithinAt)
  source' := rfl
  target' := by
    change projected S _ _ 1 = _
    rw [projected]
    simp only [Function.comp_apply,cover_zero,cover_one]
    let d : Deck M 0 := ⟨γ,hγ,0,0⟩
    rw [show (γ • I,0) = d.act (I,0) from Prod.ext rfl (Subsingleton.elim _ _),
      T.toModel.unif_deck]

variable {ι : Type} [Fintype ι] (r : S.Frames ι)

lemma loop_span {x : S.X.pt Qc} (p : Path x x) (v : ι → ℂ) :
    loopValue p (Cell.singleB Qc ℂ 1 S.X (r.B v)) ∈
      Submodule.span ℚ (range v) := by
  rw [Cell.Frames.B_apply,map_sum,map_sum]
  let cast := (algebraMap ℚ ℂ).toAddMonoidHom
  refine Submodule.sum_mem _ (fun i _ => ?_)
  have he : Cell.singleB Qc ℂ 1 S.X (r.bc i) =
      (post (S.X.pt Qc) cast).H 1 (Cell.singleB Qc ℚ 1 S.X (r.b i)) :=
    Cell.singleS_postS (SFT.anFunctor Qc) ℚ cast (r.b i)
  rw [map_smul,loopValue_smul,he,loopValue_post,smul_eq_mul,mul_comm]
  change algebraMap ℚ ℂ _ * _ ∈ _
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))

variable (f : Newform) (v : ι → ℂ)

/-- Periods are rational combinations of Betti coordinates. -/
lemma period_span (hv : S.IsClass r f v)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 M) :
    f.period γ ∈ Submodule.span ℚ (range v) := by
  obtain ⟨α,h,he⟩ := hv
  have hz := loop_span S r (loop S hγ) v
  erw [loopValue_of_integral h.closed he (loop S hγ) (smooth_projected S I (γ • I)) (fun _ => rfl),
    integral S h] at hz
  exact hz

lemma symbol_span (hM : f.level ∣ M) (hQ : ∀ n, ∃ q : ℚ, f.a n = q)
    (hv : S.IsClass r f v) (γ : SL(2, ℤ)) :
    symbol γ f ∈ Submodule.span ℚ (range v) := by
  have : NeZero M := ⟨(lt_of_lt_of_le (by decide) T.hM).ne'⟩
  obtain ⟨p, _, hp, hc⟩ := Nat.forall_exists_prime_gt_and_eq_mod (q := M) isUnit_one 0
  obtain ⟨δ,hδ,t⟩ := Transport.manin hp hc γ
  have cp : p.Coprime f.level := by
    rw [← ZMod.isUnit_iff_coprime, Transport.cast_one _ hM hc]
    exact isUnit_one
  have ne : f.a p - (p + 1) ≠ 0 := sub_ne_zero.mpr ((Weight.two.symm f).prime_ne hp cp)
  obtain ⟨q,hq⟩ := hQ p
  rw [← inv_mul_cancel_left₀ ne (symbol γ f), t f hM,
    show (f.a p - (p + 1))⁻¹ = ((q - (p + 1))⁻¹ : ℚ) by rw [hq]; push_cast; rfl,
    ← Rat.smul_def]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ (fun i _ => ?_))
  rw [← f.period_eq (gamma1_le hM (hδ i))]
  exact period_span S r f v hv (hδ i)

theorem J_span (hM : f.level ∣ M) (hQ : ∀ n, ∃ q : ℚ, f.a n = q)
    (hv : S.IsClass r f v) {m : ℕ} [NeZero m] (b : ZMod m) :
    f.J b ∈ Submodule.span ℚ (range v) := by
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective b
  let z : ℚ := a / (m:ℚ)
  obtain ⟨u,w,e⟩ := z.isCoprime_num_den
  let γ : SL(2, ℤ) := ⟨!![z.num, -w; z.den, u], by
    simp [Matrix.det_fin_two]
    linear_combination e⟩
  rw [f.J_symbol a γ]
  · exact symbol_span S r f v hM hQ hv γ
  · change (z.num:ℚ) = z * ((z.den:ℤ) : ℚ)
    push_cast
    exact (Rat.mul_den_eq_num z).symm

end OAI.NumberTheory.Transcendence.MixedTate.Twists.Symbols
