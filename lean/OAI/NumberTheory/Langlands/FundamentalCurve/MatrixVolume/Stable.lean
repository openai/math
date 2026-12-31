module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Secant
import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Overlap
import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Augment

/-! Probe stabilization assuming width saturation one size down. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

open Matrix Set Filter Topology
open scoped Analysis.Langlands.Frobenius BlockNorm ComplexOrder

variable {n : ℕ} {ι κ τ : Type} {A : StarSubalgebra ℝ (Mat n)}

variable {a : ℝ} {V : Volume n} {D E : Sq n ι} {x y : ι → Mat n}


/-- Saturation of width increments at this set of vertices. -/
def Saturation (A : StarSubalgebra ℝ (Mat n)) (a : ℝ) (V : Volume n) (ι : Type) : Prop :=
  ∀ {D : Sq n ι}, Herm A D → PSD D → ∀ (i : ι) {s : ℝ}, 0 < s →
    V.delta a D i s = s * V.v (delete D i)

namespace Laws

variable [Fintype ι] (L : Laws A a V) (S : Saturation A a V ι) {i : ι}
include L S

private lemma single_increment (hd : Herm A D) (hp : PSD D) (hy : Column A y)
    (hsupp : ∀ j ≠ i, y j = 0) :
    V.v (D + sqr y) - V.v D = width a (sqr y) i * V.v (delete D i) := by
  classical
  let s := width a (sqr y) i
  have hi : 0 ≤ theta ((sqr y) i i) :=
    div_nonneg (Complex.nonneg_iff.mp ((psd_sqr y).diag i).trace_nonneg).1 (by positivity)
  have hs : 0 ≤ s := mul_nonneg L.pos.le hi
  have he : V.v (D + sqr y) = V.v (bump a D i s) := by
    refine L.congr (hd.add hy.sqr) (hd.bump ..) ((Same.refl D).add ⟨?_,?_⟩)
    · intro j
      by_cases hj : j = i
      · subst j
        apply mul_left_cancel₀ L.pos.ne'
        simp [ width_diag L.n_pos L.pos.ne']
        rfl
      · simp [sqr,hsupp j hj,single,Ne.symm hj]
    · intro j k hjk
      by_cases hj : j = i
      · subst j; simp [sqr,hsupp k hjk.symm,single,hjk]
      · simp [sqr,hsupp j hj,single,Ne.symm hj]
  rw [he]
  rcases hs.eq_or_lt with hs | hs
  · change _ = s * _
    rw [← hs]; simp [bump,diagVal]
  · exact S hd hp i hs

private lemma single_second (hd : Herm A D) (hy : Column A y)
    (hsupp : ∀ j ≠ i, y j = 0) (hp : PSD (D - sqr y - sqr y)) :
    V.v D + V.v (D - sqr y - sqr y) = 2 * V.v (D - sqr y) := by
  have hp' : PSD (D - sqr y) := by simpa using hp.add (psd_sqr y)
  have h₁ := L.single_increment S (hd.sub hy.sqr) hp' hy hsupp
  have h₂ := L.single_increment S ((hd.sub hy.sqr).sub hy.sqr) hp hy hsupp
  have he : delete (D - sqr y - sqr y) i = delete (D - sqr y) i := by
    ext j k : 1
    simp [delete,sqr,hsupp _ j.property]
  rw [he] at h₂
  rw [sub_add_cancel] at h₁ h₂
  linarith

private def stable (a : ℝ) (V : Volume n) (D : Sq n ι) (x : ι → Mat n) (t : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → V.delta a (augment a D x t) (.inr ()) s = s * V.v D

private lemma step_stable (hd : Herm A D) (hx : Column A x) (hy : Column A y)
    (hsupp : ∀ j ≠ i, y j = 0) (hp : PSD (D - sqr y - sqr y)) (z t : ℝ)
    (h : stable a V (D - sqr y) (x - z • y) (t - a*z^2)) :
    stable a V D x t := by
  intro s hs
  apply le_antisymm
  · simpa only [L.delete_probe hd hx] using L.width_diff (hd.augment hx a t) (.inr ()) hs.le
  · have h₁ := L.twice (hd.augment hx a t) (.inr ()) (hy.atop z) hs
    rw [sub_atop L.pos.ne', sub_atop L.pos.ne',
      L.delete_probe ((hd.sub hy.sqr).sub hy.sqr)
        ((hx.sub (hy.smul z)).sub (hy.smul z)), h s hs] at h₁
    linarith only [h₁, congrArg (s * ·) (L.single_second S hd hy hsupp hp)]

private lemma stable_above (hd : Herm A D) (hp : Pos D) (hx : Column A x)
    (s : Finset ι) (hsupp : ∀ j, j ∉ s → x j = 0) :
    ∃ t : ℝ, 0 < t ∧ ∀ E : Sq n ι, Herm A E → PSD (E-D) → stable a V E x t := by
  classical
  induction s using Finset.induction_on generalizing D x with
  | empty =>
    have he : x = 0 := funext fun j => hsupp j (by simp)
    subst x
    refine ⟨1,one_pos,?_⟩
    intro E he _ s hs
    rw [Volume.delta, bump_probe, L.split he zero_le_one, L.split he (by positivity)]
    ring
  | @insert i s hi ih =>
    let u := fun j => if j = i then x j else 0
    have hu : Column A u := by
      intro j
      unfold u; split
      · exact hx _
      · exact A.zero_mem
    have hc : Continuous (fun r : ℝ => D - sqr (r • u) - sqr (r • u)) := by
      simp_rw [sqr_smul]
      fun_prop
    obtain ⟨r,hr,hrp⟩ : ∃ r : ℝ, 0 < r ∧ Pos (D - sqr (r • u) - sqr (r • u)) := by
      obtain ⟨r,hr,h⟩ := (eventually_mem_nhdsWithin.and
        ((hc.continuousWithinAt (x := 0) (s := Ioi 0)).eventually
          (pos_near (by simpa)))).exists
      exact ⟨r,hr,h ((hd.sub (hu.smul r).sqr).sub (hu.smul r).sqr).1⟩
    let z := r⁻¹
    let y := r • u
    have hy : Column A y := hu.smul r
    have hp' : Pos (D - sqr y) := by simpa [y] using hrp.add (psd_sqr y)
    have hs : ∀ j, j ∉ s → (x - z • y) j = 0 := by
      rw [show z • y = u from inv_smul_smul₀ hr.ne' u]
      intro j hj
      by_cases he : j = i
      · simp [u,he]
      · simp [u,he,hsupp j (by simp [he,hj])]
    obtain ⟨t,ht,h⟩ := ih (hd.sub hy.sqr) hp' (hx.sub (hy.smul z)) hs
    have ha := L.pos
    refine ⟨t+a*z^2,by positivity,?_⟩
    intro E he ep
    have hpe : PSD (E - sqr y - sqr y) := by
      rw [show E - sqr y - sqr y = E-D + (D - sqr y - sqr y) by abel]
      exact ep.add hrp.psd
    refine L.step_stable S he hx hy (fun j (hj : j ≠ i) => by simp [y,u,hj]) hpe z _ ?_
    rw [add_sub_cancel_right]
    exact h _ (he.sub hy.sqr) (by simpa)

omit S in
lemma loss_eq_R_of_saturated (hd : Herm A D) (hx : Column A x) {t}
    (h : ∀ s : ℝ, 0 < s → V.delta a (augment a D x t) (.inr ()) s = s * V.v D) :
    V.loss a D x t = V.R a D x := by
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (L.loss_tendsto hd hx) ?_
  filter_upwards [eventually_gt_atTop t] with u hu
  specialize h (u-t) (sub_pos.mpr hu)
  rw [Volume.delta,bump_probe,add_sub_cancel] at h
  unfold Volume.loss
  linarith

lemma stable_loss (hd : Herm A D) (hp : Pos D) (hx : Column A x) :
    ∃ t : ℝ, 0 < t ∧ ∀ E : Sq n ι, Herm A E → PSD (E-D) → V.loss a E x t = V.R a E x := by
  obtain ⟨t,ht,h⟩ := L.stable_above S hd hp hx Finset.univ (by simp)
  exact ⟨t,ht,fun E he ep => L.loss_eq_R_of_saturated he hx (h E he ep)⟩

end Laws
end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
