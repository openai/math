module

public import OAI.NumberTheory.Langlands.Price.Jet
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import OAI.NumberTheory.Langlands.Price.CompareBasic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Speed estimates: masses
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Price

open Filter Set Topology

/-- A locally touching minorant has this derivative. -/
def Subjet (f : ℝ → ℝ) (t d : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, g t = f t ∧ g ≤ᶠ[𝓝 t] f ∧ HasDerivAt g d t

namespace Subjet

variable {f g : ℝ → ℝ} {d e t a b : ℝ}

lemma sub (h : Subjet f t d) (hg : HasDerivAt g e t) :
    Subjet (fun t => f t - g t) t (d-e) := by
  obtain ⟨p,r,m,n⟩ := h
  exact ⟨_, by simp [r], m.mono fun _ e => sub_le_sub e le_rfl, n.sub hg⟩


lemma maximum {x y : ℝ} (c : ContinuousOn f (Icc a b)) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (h : ∀ t ∈ Icc a b, ∃ d, Subjet f t d ∧ 0 ≤ (y-t)*d) :
    f x ≤ f y := by
  have u (ε : ℝ) (e : 0 < ε) : f x - ε * (y-x)^2 ≤ f y := by
    let g t := f t - ε * (y-t)^2
    obtain ⟨t,ht,m⟩ := isCompact_Icc.exists_isMaxOn ⟨x,hx⟩
      (show ContinuousOn g _ by unfold g; fun_prop)
    obtain ⟨d,p,v⟩ := h t ht
    obtain ⟨s,r,n,k⟩ := p.sub
      ((((hasDerivAt_id' t).const_sub y).pow 2).const_mul ε)
    have ms : IsLocalMaxOn s (Icc a b) t := by
      filter_upwards [self_mem_nhdsWithin, n.filter_mono nhdsWithin_le_nhds] with z hz w
      rw [r]; exact w.trans (m hz)
    have le := ms.hasFDerivWithinAt_nonpos k.hasFDerivAt.hasFDerivWithinAt
      (y := y-t) (mem_posTangentConeAt_of_segment_subset
        ((convex_Icc ..).segment_subset ht (by simpa using hy)))
    simp at le
    have : t = y := by
      by_contra ne
      nlinarith only [le,v,mul_pos e (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm ne)))]

    subst t; simpa [g] using m hx
  have c : ContinuousAt (fun ε => f x - ε * (y-x)^2) 0 := by fun_prop
  simpa using le_of_tendsto (c.continuousWithinAt (s := Ioi 0))
    (eventually_mem_nhdsWithin.mono u)

lemma increasing (ab : a ≤ b) (c : ContinuousOn f (Icc a b))
    (h : ∀ t ∈ Icc a b, ∃ d, Subjet f t d ∧ 0 ≤ d) :
    f a ≤ f b := maximum c (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab)
      fun t ht => (h t ht).imp fun _ ⟨p,n⟩ => ⟨p,mul_nonneg (sub_nonneg.mpr ht.2) n⟩

lemma decreasing (ab : a ≤ b) (c : ContinuousOn f (Icc a b))
    (h : ∀ t ∈ Icc a b, ∃ d, Subjet f t d ∧ d ≤ 0) :
    f b ≤ f a := maximum c (right_mem_Icc.mpr ab) (left_mem_Icc.mpr ab)
      fun t ht => (h t ht).imp fun _ ⟨p,n⟩ =>
        ⟨p,mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht.1) n⟩



lemma log (h : Subjet f t d) (pos : 0 < f t) :
    Subjet (fun s => Real.log (f s)) t (d / f t) := by
  obtain ⟨p,r,m,n⟩ := h
  rw [← r] at pos ⊢
  refine ⟨_, by rw [r], ?_, n.log pos.ne'⟩
  filter_upwards [m, n.continuousAt.tendsto.eventually_const_lt pos]
    using fun _ a b => Real.log_le_log b a

end Subjet

variable {C : TriCat.{0}} {P : ℂ → Price C} {a b t : ℝ} {z z' : ℝ → ℂ}

lemma Germ.massSubjet (h : Germ P (z t)) {w : ℂ} (d : HasDerivAt z w t) (X : C) :
    Subjet (fun s => (P (z s)).mass X) t
      (w * (P (z t)).tangent (jet P (z t)) X).re := by
  refine ⟨fun s => ((P (z t)).tangent (P (z s)).Z X).re, by simp [tangent_Z], ?_,
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((h.hasDeriv_tangent X).scomp t d)⟩
  filter_upwards [(h.continuousAt.comp d.continuousAt).tendsto.eventually
    ((P (z t)).eventually_close (by norm_num : (0:ℝ) < 1/4))]
    using fun _ c => (Complex.re_le_norm _).trans (c.tangent_norm X)


structure Flight (P : ℂ → Price C) (a b : ℝ) (z z' : ℝ → ℂ) : Prop where
  le : a ≤ b
  germ : ∀ t ∈ Icc a b, Germ P (z t)
  der : ∀ t ∈ Icc a b, HasDerivAt z (z' t) t
  cont : ContinuousOn z' (Icc a b)

namespace Flight

open CategoryTheory Limits

variable (h : Flight P a b z z')

include h

lemma continuousAt (ht : t ∈ Icc a b) :
    ContinuousAt (fun s => P (z s)) t :=
  (h.germ t ht).continuousAt.comp (h.der t ht).continuousAt

lemma continuousOn : ContinuousOn (fun s => P (z s)) (Icc a b) :=
  fun _ ht => (h.continuousAt ht).continuousWithinAt

lemma mono {c d : ℝ} (ac : a ≤ c) (cd : c ≤ d) (db : d ≤ b) :
    Flight P c d z z' :=
  let i := Icc_subset_Icc ac db
  ⟨cd, fun _ ht => h.germ _ (i ht), fun _ ht => h.der _ (i ht), h.cont.mono i⟩

variable {x y : ℝ} {f g : ℝ → ℝ}

lemma mass_compare (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (d : ∀ t ∈ Icc a b, HasDerivAt f (g t) t)
    (s : ∀ t ∈ Icc a b, ∀ v ∈ velocities P (z t), 0 ≤ (y-t) * ((z' t * v).re - g t))
    (X : C) :
    (P (z x)).mass X ≤ Real.exp (f x - f y) * (P (z y)).mass X := by
  by_cases xz : IsZero X
  · simp [mass_of_isZero _ xz]
  have m t : 0 < (P (z t)).mass X := mass_pos_iff _ |>.mpr xz
  have l : Real.log ((P (z x)).mass X) - f x ≤ Real.log ((P (z y)).mass X) - f y := by
    refine Subjet.maximum (f := fun t => Real.log ((P (z t)).mass X) - f t)
      (((continuous_mass X).comp_continuousOn h.continuousOn).log
        (fun t _ => (m t).ne') |>.sub (fun t ht => (d t ht).continuousAt.continuousWithinAt))
      hx hy ?_
    intro t ht
    refine ⟨_, (((h.germ t ht).massSubjet (h.der t ht) X).log (m t)).sub (d t ht), ?_⟩
    obtain ⟨v,w,e⟩ := Germ.tangentVelocity (P := P) (m t)
    rw [e,mul_left_comm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, mul_div_cancel_left₀ _ (m t).ne']
    exact s t ht v w
  rw [← Real.log_le_log_iff (m x) (mul_pos (Real.exp_pos _) (m y)),
    Real.log_mul (Real.exp_pos _).ne' (m y).ne', Real.log_exp]
  linarith


lemma mass_upper
    (d : ∀ t ∈ Icc a b, HasDerivAt f (g t) t)
    (s : ∀ t ∈ Icc a b, ∀ v ∈ velocities P (z t), (z' t * v).re ≤ g t)
    (X : C) :
    (P (z b)).mass X ≤ Real.exp (f b - f a) * (P (z a)).mass X :=
  h.mass_compare (right_mem_Icc.mpr h.le) (left_mem_Icc.mpr h.le) d
    (fun t ht v w => mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr ht.1) (sub_nonpos.mpr (s t ht v w))) X

lemma mass_lower
    (d : ∀ t ∈ Icc a b, HasDerivAt f (g t) t)
    (s : ∀ t ∈ Icc a b, ∀ v ∈ velocities P (z t), g t ≤ (z' t * v).re)
    (X : C) :
    (P (z a)).mass X ≤ Real.exp (f a - f b) * (P (z b)).mass X :=
  h.mass_compare (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) d
    (fun t ht v w => mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (s t ht v w))) X

end Flight
end OAI.NumberTheory.Langlands.Price
