module

public import OAI.NumberTheory.Langlands.Price.AffineJet
import OAI.NumberTheory.Langlands.Price.CompareBasic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Prices over the upper half-plane
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Price

open Filter Set Topology
open Complex (I)
open scoped Real

variable {C : TriCat.{0}} {P : ℂ → Price C} {J : ℝ} {z w : ℂ}

/-- The initial control on phase velocities. -/
structure Vertical (P : ℂ → Price C) (J : ℝ) : Prop where
  nonneg : 0 ≤ J
  germ {z : ℂ} : 0 < z.im → Germ P z
  disk {z : ℂ} : 0 < z.im → ∀ v ∈ velocities P z, ‖2 * z.im * v + I * J‖ ≤ J

/-- Pivot inequality for all centers up to a given radius. -/
def Pivot (P : ℂ → Price C) (r j : ℝ) : Prop :=
  ∀ {z : ℂ}, 0 < z.im → ∀ ξ : ℂ, ξ.im = z.im → ‖ξ‖ ≤ r →
    ∀ v ∈ velocities P z, (ξ^2 * v).im ≤ j * ξ.im

lemma Pivot.mono {r s i j : ℝ} (h : Pivot P r i) (l : s ≤ r) (e : i ≤ j) : Pivot P s j :=
  fun hz ξ y t v hv => (h hz ξ y (t.trans l) v hv).trans (by rw [y]; gcongr)

lemma upper_nhds (hz : 0 < z.im) : uhp ∈ 𝓝 z :=
  Complex.continuous_im.continuousAt.tendsto (Ioi_mem_nhds hz)


lemma Initial.toVertical {D : ℕ} (h : Initial P J) (p : IsPolyOn P uhp D) (j : 0 ≤ J) :
    Vertical P J where
  nonneg := j
  germ hz := p.toGerm (upper_nhds hz)
  disk {z} hz v hv := by
    rw [add_comm]
    exact (p.toGerm (upper_nhds hz)).disk.mp (fun X => by rw [add_comm]; exact h hz X) v hv

namespace Vertical

variable (h : Vertical P J) {v : ℂ}

include h

lemma speed (hz : 0 < z.im) (v) (hv : v ∈ velocities P z) :
    ‖v‖ ≤ J/z.im := by
  rw [le_div_iff₀' hz]
  have m := (norm_sub_le (2 * z.im * v + I * J) (I * J)).trans
    (add_le_add (h.disk hz v hv) le_rfl)
  rw [add_sub_cancel_right, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
    Real.norm_of_nonneg hz.le, Complex.norm_real, Real.norm_of_nonneg h.nonneg] at m
  norm_num at m
  linarith

lemma phase_velocity (hz : 0 < z.im) (hv : v ∈ velocities P z) (u : ℂ) :
    2 * z.im * (u*v).im ≤ J * (‖u‖ - u.re) := by
  have m : (u * (2 * z.im * v + I * J)).im ≤ ‖u‖ * J :=
    (Complex.im_le_norm _).trans (by rw [norm_mul]; gcongr; exact h.disk hz v hv)
  simp at m ⊢
  linarith only [m]

lemma im_nonpos (hz : 0 < z.im) (hv : v ∈ velocities P z) : v.im ≤ 0 := by
  apply nonpos_of_mul_nonpos_right _ (by positivity : 0 < 2 * z.im)
  simpa using h.phase_velocity hz hv 1

lemma pivot (r) : Pivot P r J := by
  intro z hz ξ y _ v hv
  apply le_of_mul_le_mul_left (a := 2*z.im) _ (by positivity)
  refine (h.phase_velocity hz hv (ξ^2)).trans (le_of_eq ?_)
  rw [norm_pow, Complex.sq_norm, Complex.normSq_apply, pow_two, Complex.mul_re,y]
  ring

lemma close (hz : 0 < z.im) (hw : 0 < w.im) :
    (P z).Close (P w) (J/min z.im w.im * ‖w-z‖) := by
  have m := lt_min hz hw
  have l {x} (i : x ∈ segment ℝ z w) : min z.im w.im ≤ x.im :=
    (convex_halfSpace_ge Complex.imCLM.isLinear _).segment_subset
      (min_le_left z.im w.im) (min_le_right z.im w.im) i
  have j := h.nonneg
  exact close_line (fun _ i => h.germ (m.trans_le (l i))) (by positivity)
    (fun _ i v hv => (h.speed (m.trans_le (l i)) v hv).trans (by gcongr; exact l i))


lemma close_small {s : ℝ} (hz : 0 < z.im) (hs : s ≤ 1/2) (d : ‖w-z‖ ≤ s*z.im) :
    (P z).Close (P w) (2 * J * s) := by
  have hw : z.im/2 ≤ w.im := by
    have m := Complex.im_le_norm (z-w)
    rw [norm_sub_rev,Complex.sub_im] at m
    linarith [mul_le_mul_of_nonneg_right hs hz.le]
  have j := h.nonneg
  refine (h.close hz ((half_pos hz).trans_le hw)).mono ?_
  calc
    _ ≤ J / (z.im/2) * (s*z.im) := by gcongr; exact le_min (half_le_self hz.le) hw
    _ = _ := by field_simp

omit h in
lemma deriv_pair {f g : ℝ → ℝ} {t a b} (df : HasDerivAt f a t) (dg : HasDerivAt g b t) :
    HasDerivAt (fun s => (⟨f s,g s⟩ : ℂ)) ⟨a,b⟩ t := by
  have := df.ofReal_comp.add (dg.ofReal_comp.mul_const I)
  simpa only [Pi.add_def, Complex.mk_eq_add_mul_I] using! this

lemma upward {x a b : ℝ} (ap : 0 < a) (ab : a ≤ b) :
    Flight P a b (fun t => ⟨x,t⟩) (fun _ => I) :=
  ⟨ab,fun _ i => h.germ (ap.trans_le i.1),
    fun t _ => deriv_pair (hasDerivAt_const ..) (hasDerivAt_id' t),continuousOn_const⟩


lemma mass (hz : 0 < z.im) (y : z.im ≤ w.im) (x : z.re = w.re) (X : C) :
    (P z).mass X ≤ (P w).mass X := by
  simpa [show (⟨w.re,z.im⟩ : ℂ) = z by rw [← x]] using
    (h.upward (x := w.re) hz y).mass_lower (fun _ _ => hasDerivAt_const _ 0)
      (fun _ i _ j => by simpa using h.im_nonpos (hz.trans_le i.1) j) X

private lemma ramp (hz : 0 < z.im) (hw : 0 < w.im) (x : z.re < w.re) :
    (P z).UpperLoss (P w) ((J * (√w.im - √z.im)^2 / (w.re-z.re))/π) := by
  let a := w.re-z.re
  let b := √w.im - √z.im
  let y t := √z.im + b*t
  let q (t : ℝ) : ℂ := ⟨z.re+a*t, y t ^ 2⟩
  let q' (t : ℝ) : ℂ := ⟨a, 2*y t*b⟩
  have yy t (i : t ∈ Icc (0:ℝ) 1) : 0 < (q t).im := by
    apply pow_pos
    rcases le_total 0 b with l|l
    · have := i.1; unfold y; positivity
    · unfold y
      linarith [mul_le_mul_of_nonpos_left i.2 l, Real.sqrt_pos.mpr hw, show b = _ from rfl]
  have f : Flight P 0 1 q q' := by
    refine ⟨zero_le_one,fun _ i => h.germ (yy _ i), ?_, ?_⟩

    · intro t _
      simpa [q,q',y] using! deriv_pair
        (((hasDerivAt_id' t).const_mul a).const_add z.re)
        ((((hasDerivAt_id' t).const_mul b).const_add (√z.im)).pow 2)
    · unfold q' y; simp only [Complex.mk_eq_add_mul_I]; fun_prop
  have ap := sub_pos.mpr x
  have vel t (i : t ∈ Icc (0:ℝ) 1) (v) (hv : v ∈ velocities P (q t)) :
      (q' t * v).im ≤ J*b^2/a := by
    rw [le_div_iff₀ ap]
    have y2 := yy t i
    have len : 2*a*(‖q' t‖-a) ≤ (2*y t*b)^2 := by
      have m := Complex.sq_norm (q' t)
      rw [Complex.normSq_apply] at m
      change _ = a*a + (2*y t*b)*(2*y t*b) at m
      linarith only [m,sq_nonneg (‖q' t‖ - a)]
    have m := h.phase_velocity y2 hv (q' t)
    change 2 * y t^2 * _ ≤ J * (‖q' t‖ - a) at m
    apply le_of_mul_le_mul_left _ (show 0 < y t^2 from y2)
    change _ * (_ * a) ≤ _
    linarith only [mul_le_mul_of_nonneg_left len h.nonneg,
      mul_le_mul_of_nonneg_left m (show 0 ≤ a from ap.le)]
  have d t : HasDerivAt (fun t => J*b^2/a * t) (J*b^2/a) t := by
    simpa using (hasDerivAt_id' t).const_mul (J*b^2/a)
  simpa [q,y,a,b, Real.sq_sqrt hz.le, Real.sq_sqrt hw.le] using
    f.phase (fun t _ => d t) continuousOn_const vel

lemma horizontal (hz : 0 < z.im) (y : z.im = w.im) (x : z.re ≤ w.re) :
    (P z).UpperLoss (P w) 0 := by
  rcases x.eq_or_lt with e|lt
  · rw [Complex.ext e y]
    intro a X l; simpa
  simpa [y] using h.ramp hz (y ▸ hz) lt

lemma bridge (hz : 0 < z.im) (hw : 0 < w.im) {a : ℝ} (ap : 0 < a)
    (x : a ≤ w.re-z.re) :
    (P z).UpperLoss (P w) (J*((z.im+w.im)/a)) := by
  have j := h.nonneg
  refine (h.ramp hz hw (by linarith)).mono ?_
  rw [mul_div_assoc]
  have xp : 0 < w.re - z.re := ap.trans_le x
  refine (div_le_self (by positivity) (by linarith [Real.two_le_pi])).trans ?_
  gcongr
  nlinarith [Real.sq_sqrt hz.le, Real.sq_sqrt hw.le, Real.sqrt_nonneg z.im,
    Real.sqrt_nonneg w.im]

end Vertical
end OAI.NumberTheory.Langlands.Price
