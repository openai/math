module

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Stable
import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Overlap
import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Compression
import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Schur

/-! Saturation on the positive cone. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

open Matrix Set Filter Topology
open scoped Analysis.Langlands.Frobenius BlockNorm ComplexOrder

variable {n : ℕ} {ι κ τ : Type} {A : StarSubalgebra ℝ (Mat n)}

variable {a : ℝ} {V : Volume n} {D E : Sq n ι} {x y : ι → Mat n}


private lemma back {t : ℝ} {g g' : ℝ → ℝ}
    (hc : Continuous g)
    (hd : ∀ x, HasDerivWithinAt g (g' x) (Ici x) x)
    (hb : ∀ x ∈ Ico (0:ℝ) 1, -g' x ≤ t * g x) (he : g 1 = 0) : g 0 ≤ 0 := by
  let B := fun x => Real.exp (t*x) * g x
  have hB x : HasDerivWithinAt B
      (Real.exp (t*x) * (t*1) * g x + Real.exp (t*x) * g' x) (Ici x) x :=
    (((hasDerivAt_id' x).const_mul t).exp.hasDerivWithinAt).mul (hd x)
  have h : g 0 ≤ B 1 := by
    refine image_le_of_deriv_right_le_deriv_boundary continuousOn_const
      (fun x _ => hasDerivWithinAt_const x _ (g 0)) (by simp [B])
      (by unfold B; fun_prop) (fun x _ => hB x) ?_ (right_mem_Icc.mpr zero_le_one)
    intro x hx
    linarith only [mul_le_mul_of_nonneg_left (hb x hx) (Real.exp_pos (t*x)).le]
  simpa [B,he] using h

lemma bump_aug (a : ℝ) (D : Sq n ι) (x) (t) (i : ι) (s) :
    bump a (augment a D x t) (.inl i) s = augment a (bump a D i s) x t := by
  classical
  ext (j|j) (k|k) : 1 <;> simp [bump,augment,attach,single]

private def gap (a : ℝ) (V : Volume n) (D : Sq n ι) (i : ι) (s : ℝ) :=
  s * V.v (delete D i) - (V.v (bump a D i s) - V.v D)

private def rate (a : ℝ) (V : Volume n) (D : Sq n ι) (i : ι) (s : ℝ) (x : ι → Mat n) :=
  s * (-V.R a (delete D i) (fun j => x j.val)) -
    (-V.R a (bump a D i s) x - (-V.R a D x))

namespace Laws

variable [Fintype ι] (L : Laws A a V) {i : ι} {s t : ℝ}
include L

private lemma rate_bound (hd : Herm A D) (hx : Column A x) (hs : 0 < s) (ht : 0 < t)
    (he : V.loss a (delete D i) (fun j => x j.val) t =
      V.R a (delete D i) (fun j => x j.val)) :
    -rate a V D i s x ≤ t * gap a V D i s := by
  rw [rate, ← he]
  refine le_of_tendsto (tendsto_const_nhds.sub
    ((L.loss_tendsto (hd.bump ..) hx).neg.sub (L.loss_tendsto hd hx).neg)).neg ?_
  filter_upwards [eventually_gt_atTop t] with T hT
  have h := L.projection hd i x hx hs ht hT
  rw [Volume.delta, bump_aug, Volume.delta] at h
  unfold gap Volume.loss
  linarith only [h]

lemma continuous_v {X : Type*} [TopologicalSpace X] {f : X → Sq n ι}
    (hc : Continuous f) (h : ∀ x, Herm A (f x)) :
    Continuous (fun x => V.v (f x)) :=
  L.lip.continuous.comp (hc.subtype_mk h)

private lemma continuous_gap {d : ℝ → Sq n ι} (hc : Continuous d)
    (h : ∀ x, Herm A (d x)) (i : ι) (s : ℝ) :
    Continuous (fun x => gap a V (d x) i s) := by
  classical
  exact (continuous_const.mul (L.continuous_v (hc.matrix_submatrix _ _)
    (fun x => (h x).delete i))).sub
    ((L.continuous_v (hc.add continuous_const)
      (fun x => (h x).bump ..)).sub (L.continuous_v hc h))

private lemma deriv_gap (hd : Herm A D) (hx : Column A x) (i) (s r : ℝ) :
    HasDerivWithinAt (fun r => gap a V (D - r • sqr x) i s)
      (rate a V (D - r • sqr x) i s x) (Ici r) r := by
  classical
  simp only [gap,rate,bump_sub]
  have hy : Column A (fun j : Without i => x j.val) := fun _ => hx _
  exact ((L.deriv_backward (hd.delete i) hy r).const_mul s).sub
    ((L.deriv_backward (hd.bump ..) hx r).sub (L.deriv_backward hd hx r))

private lemma propagate_sqr (S : Saturation A a V (Without i))
    (hd : Herm A D) (hp : Pos D) (hx : Column A x) (hs : 0 < s)
    (hz : gap a V D i s = 0) : gap a V (D + sqr x) i s = 0 := by
  classical
  let E := D + sqr x
  have he : Herm A E := hd.add hx.sqr
  refine le_antisymm ?_ (sub_nonneg.mpr (L.width_diff he i hs.le))
  have hy : Column A (fun j : Without i => x j.val) := fun _ => hx _
  obtain ⟨t,ht,h⟩ := L.stable_loss S (hd.delete i) (hp.submatrix Subtype.val_injective) hy
  suffices gap a V (E - (0:ℝ) • sqr x) i s ≤ 0 by simpa [E]
  have hc := L.continuous_gap (by fun_prop) (fun r => he.sub (hx.sqr.smul r)) i s
  refine back (t := t) hc (L.deriv_gap he hx i s) ?_ (by simpa [E])
  intro r hr
  have herm := he.sub (hx.sqr.smul r)
  have le : PSD (E - r • sqr x - D) := by
    rw [show E - r • sqr x - D = (1-r) • sqr x by rw [sub_smul,one_smul]; unfold E; abel]
    exact (psd_sqr x).smul (sub_nonneg.mpr hr.2.le)
  exact L.rate_bound herm hx hs ht (h _ (herm.delete i) (le.submatrix Subtype.val))

private lemma propagate (S : Saturation A a V (Without i)) (hs : 0 < s)
    (he : Herm A E) (pe : PSD E) :
    ∀ {F : Sq n ι}, Herm A F → Pos F → gap a V F i s = 0 → gap a V (F+E) i s = 0 := by
  refine psd_induction (fun E => ∀ {F}, Herm A F → Pos F → gap a V F i s = 0 →
    gap a V (F+E) i s = 0) (by simp) ?_ ?_ he pe
  · intro X Y hx _ px _ ix iy F hf pf z
    rw [← add_assoc]
    exact iy (hf.add hx) (pf.add px) (ix hf pf z)
  · exact fun _ hx _ hf pf => L.propagate_sqr S hf pf hx hs

omit [Fintype ι] L in
private def restore (i : ι) : Without i ⊕ Unit ≃ ι :=
  Equiv.ofBijective (Sum.elim Subtype.val (fun _ => i)) (by
    constructor
    · rintro (j|_) (k|_) h
      · exact congrArg _ (Subtype.ext h)
      · exact (j.property h).elim
      · exact (k.property h.symm).elim
      · rfl
    · intro j
      by_cases hj : j = i
      · exact ⟨.inr (),hj.symm⟩
      · exact ⟨.inl ⟨j,hj⟩,rfl⟩)

private lemma gap_init [DecidableEq ι] (i : ι) {r : ℝ} (hr : 0 < r) (hs : 0 < s) :
    gap a V (r • (1 : Sq n ι)) i s = 0 := by
  let D := r • (1 : Sq n ι)
  have hd : Herm A D := Herm.one.smul _
  have he (s : ℝ) (hs : 0 ≤ s) :
      V.v (bump a D i s) = (r*a+s) * V.v (delete D i) := by
    rw [← L.perm (restore i) (hd.bump ..), ← L.split (hd.delete i)
      (add_nonneg (mul_pos hr L.pos).le hs)]
    congr 1
    rw [show ⇑(restore i) = Sum.elim Subtype.val (fun _ => i) from rfl]
    ext (j|j) (k|k) : 1
    · simp [bump,augment,attach,single,delete,Ne.symm j.property]
    · simp [bump,augment,attach,single,D,one_apply,j.property,Ne.symm j.property]
    · simp [bump,augment,attach,single,D,one_apply,Ne.symm k.property]
    · simp [bump,augment,attach,D,diagVal,add_div,L.pos.ne',add_smul]
  have he0 : V.v D = r*a * V.v (delete D i) := by simpa [bump,diagVal] using he 0 le_rfl
  change gap a V D i s = 0
  rw [gap, he s hs.le, he0]
  ring

private lemma sat (S : ∀ i : ι, Saturation A a V (Without i)) :
    Saturation A a V ι := by
  classical
  intro D hd hp i s hs
  suffices gap a V D i s = 0 from (sub_eq_zero.mp this).symm
  have hc := (L.continuous_gap (by fun_prop)
    (fun r => (Herm.one.smul r).add hd) i s).continuousWithinAt (x := 0) (s := Ioi 0)
  have hz : gap a V ((0:ℝ) • 1+D) i s = 0 := by
    refine tendsto_nhds_unique_of_eventuallyEq hc tendsto_const_nhds ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact L.propagate (S i) hs hd hp (Herm.one.smul r) (Pos.one.smul hr)
      (L.gap_init i hr hs)
  simpa using hz

theorem saturation : Saturation A a V ι := by
  classical
  induction h : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    refine L.sat (fun i => ih _ ?_ rfl)
    rw [← h]
    exact Fintype.card_subtype_lt (by simp : ¬ i ≠ i)

end Laws
end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
