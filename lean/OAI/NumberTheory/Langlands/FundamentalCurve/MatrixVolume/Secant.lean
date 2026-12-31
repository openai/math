module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.PSD
public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Frame
public import Mathlib.Analysis.Calculus.Deriv.Basic
import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Mean
import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Force
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Pointwise derivative bounds

Starting from the differentiable-point formula, prove monotonicity
of volume and loss for PSD increments. Then bound the supremum loss
by forward and backward secants, so the left derivative formula
holds everywhere.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

open Matrix Set Filter Topology
open scoped Analysis.Langlands.Frobenius BlockNorm ComplexOrder

variable {n : ℕ} {ι κ τ : Type} {A : StarSubalgebra ℝ (Mat n)}

variable {a : ℝ} {V : Volume n} {D E : Sq n ι} {x y : ι → Mat n}

variable [Fintype ι]

private lemma mono_criterion {f g : space A ι → ℝ}
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g)
    (h : ∀ (d : space A ι), DifferentiableAt ℝ f d → DifferentiableAt ℝ g d →
      ∀ x (hx : Column A x), 0 ≤ fderiv ℝ f d hx.sqr.vec)
    (hD : Herm A D) (hE : Herm A E) (hp : PSD (E-D)) :
    f hD.vec ≤ f hE.vec := by
  have hh := segment_bound_aux isOpen_univ (locallyLipschitzOn_univ.mpr hf)
    (locallyLipschitzOn_univ.mpr hg) zero_le_one
    (x := hD.vec) (v := hE.vec - hD.vec) (c := 0) (fun _ _ => mem_univ _)
  simp only [mul_zero, one_smul, zero_smul, add_sub_cancel, add_zero, sub_nonneg] at hh
  apply hh
  intro d _ hd hd'
  obtain ⟨x,hx,hxx⟩ := sum_squares (hE.sub hD).over hp
  have heq : hE.vec - hD.vec = ∑ i, (hx i).sqr.vec := by
    apply Subtype.ext; simpa using hxx
  rw [heq, map_sum]
  exact Finset.sum_nonneg fun i _ => h d hd hd' _ (hx i)

/-- Supremum loss. -/
def Volume.R (V : Volume n) (a : ℝ) (D : Sq n ι) (x : ι → Mat n) :=
  sSup (V.loss a D x '' Ioi 0)

namespace Laws

variable (L : Laws A a V)
include L

lemma mono (hD : Herm A D) (hE : Herm A E) (hp : PSD (E-D)) :
    V.v D ≤ V.v E := by
  refine mono_criterion L.lip L.lip ?_ hD hE hp
  intro d hd _ x hx
  exact (L.loss_nonneg (herm d) hx zero_le_one).trans ((L.isLUB hd hx).1 ⟨1,(one_pos : (0:ℝ) < 1),rfl⟩)

lemma mono_loss (hD : Herm A D) (hE : Herm A E) (hp : PSD (E-D))
    (hx : Column A x) {t : ℝ} (ht : 0 < t) :
    V.loss a D x t ≤ V.loss a E x t := by
  let f (d : space A ι) := V.v d.val
  let F := Frame.probe hx a t
  let g (d : space A ι) := V.loss a d.val x t
  refine mono_criterion (L.lip_loss hx t) L.lip ?_ hD hE hp
  intro d hg hf y hy
  change 0 ≤ fderiv ℝ g d hy.sqr.vec
  change DifferentiableAt ℝ g d at hg
  change DifferentiableAt ℝ f d at hf
  have he : F.eval V = t • f - g := by
    funext d
    exact (sub_sub_cancel _ _).symm
  have hder : HasFDerivAt (F.eval V) (t • fderiv ℝ f d - fderiv ℝ g d) d := by
    rw [he]; exact (hf.hasFDerivAt.const_smul t).sub hg.hasFDerivAt
  have hle : fderiv ℝ (F.eval V) d hy.sqr.vec ≤ t * fderiv ℝ f d hy.sqr.vec := by
    apply (F.isLUB L hder.differentiableAt hy).2
    rintro _ ⟨u,hu,rfl⟩
    apply le_trans _ (mul_le_mul_of_nonneg_left ((L.isLUB hf hy).1 ⟨u,hu,rfl⟩) ht.le)
    change V.loss a (augment a d.val x t) (Sum.elim y 0) u ≤ t * V.loss a d.val y u
    unfold Volume.loss
    linarith [L.two (herm d) x y hx hy ht hu]
  rw [hder.fderiv, _root_.sub_apply, _root_.smul_apply,
    smul_eq_mul] at hle
  linarith only [hle]

lemma loss_forward (hD : Herm A D) (hx : Column A x) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    V.loss a D x t ≤ (V.v (D + s • sqr x) - V.v D) / s := by
  refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
  let f (d : space A ι) := V.v d.val
  let S := {d : space A ι | c < V.loss a d.val x t}
  have hS : IsOpen S := isOpen_lt continuous_const (L.lip_loss hx t).continuous
  have hm (u) (hu : u ∈ Icc 0 s) : hD.vec + u • hx.sqr.vec ∈ S := by
    refine hc.trans_le (L.mono_loss hD (herm _) ?_ hx ht)
    simpa using (psd_sqr x).smul hu.1
  have h (d) (hd : d ∈ S) (hf : DifferentiableAt ℝ f d) :
      c ≤ fderiv ℝ f d hx.sqr.vec :=
    (le_of_lt hd).trans ((L.isLUB hf hx).1 ⟨t,ht,rfl⟩)
  have H := segment_bound hS L.lip.locallyLipschitzOn hs.le hm h
  rw [le_div_iff₀ hs, mul_comm]
  rw [sub_zero, zero_smul, add_zero] at H
  exact H

lemma R_isLUB (hD : Herm A D) (hx : Column A x) :
    IsLUB (V.loss a D x '' Ioi 0) (V.R a D x) := by
  refine isLUB_csSup ((nonempty_Ioi).image _) ⟨(V.v (D + (1:ℝ) • sqr x) - V.v D) / 1, ?_⟩
  rintro _ ⟨t,ht,rfl⟩
  exact L.loss_forward hD hx ht one_pos

lemma loss_le_R (hD : Herm A D) (hx : Column A x) (t : ℝ) :
    V.loss a D x t ≤ V.R a D x :=
  (L.loss_mono hD hx (le_max_left t 1)).trans
    ((L.R_isLUB hD hx).1 ⟨_,(one_pos.trans_le (le_max_right t 1)),rfl⟩)

lemma loss_tendsto (hD : Herm A D) (hx : Column A x) :
    Tendsto (V.loss a D x) atTop (𝓝 (V.R a D x)) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    obtain ⟨_,⟨t,_,rfl⟩,ht⟩ := (L.R_isLUB hD hx).exists_between hb
    filter_upwards [eventually_ge_atTop t] with u hu
    exact ht.1.trans_le (L.loss_mono hD hx hu)
  · intro b hb
    exact Eventually.of_forall fun t => (L.loss_le_R hD hx t).trans_lt hb

lemma R_forward (hD : Herm A D) (hx : Column A x) {s : ℝ} (hs : 0 < s) :
    V.R a D x ≤ (V.v (D + s • sqr x) - V.v D) / s := by
  apply (L.R_isLUB hD hx).2
  rintro _ ⟨t,ht,rfl⟩
  exact L.loss_forward hD hx ht hs

lemma R_backward (hD : Herm A D) (hx : Column A x) {s : ℝ} (hs : 0 < s) :
    (V.v D - V.v (D - s • sqr x)) / s ≤ V.R a D x := by
  classical
  let f (d : space A ι) := V.v d.val
  let d := hD.vec
  let e : space A ι := Herm.one.vec
  let v := hx.sqr.vec
  let S := {y : space A ι | Pos (d - y).val}
  have hS : IsOpen S := isOpen_pos.preimage (continuous_const.sub continuous_id)
  have h (y) (hy : y ∈ S) (hf : DifferentiableAt ℝ f y) :
      -(V.R a D x) ≤ fderiv ℝ f y (-v) := by
    rw [map_neg, neg_le_neg_iff]
    apply (L.isLUB hf hx).2
    rintro _ ⟨t,ht,rfl⟩
    exact (L.mono_loss (herm y) hD (Pos.psd hy) hx ht).trans (L.loss_le_R hD hx t)
  have hh : ∀ r : ℝ, 0 < r →
      s * -(V.R a D x) ≤ f (d - r • e - s • v) - f (d - r • e) := by
    intro r hr
    have hm (t) (ht : t ∈ Icc 0 s) : d - r • e + t • -v ∈ S := by
      change Pos (d - (d - r • e + t • -v)).val
      rw [smul_neg, ← sub_eq_add_neg, sub_sub, sub_sub_cancel]
      exact (Pos.one.smul hr).add ((psd_sqr x).smul ht.1)
    simpa only [sub_zero, smul_neg, ← sub_eq_add_neg, zero_smul] using
      segment_bound (f := f) hS L.lip.locallyLipschitzOn hs.le hm h
  have hc : Continuous (fun r : ℝ => f (d - r • e - s • v) - f (d - r • e)) := by
    have hf : Continuous f := L.lip.continuous
    fun_prop
  have hb := ge_of_tendsto (hc.continuousWithinAt (x := 0) (s := Ioi 0))
    (eventually_mem_nhdsWithin.mono hh)
  change (f d - f (d - s • v)) / s ≤ _
  rw [div_le_iff₀ hs]
  simp only [zero_smul, sub_zero] at hb
  linarith

lemma tendsto_backward (hD : Herm A D) (hx : Column A x) :
    Tendsto (fun s : ℝ => (V.v D - V.v (D - s • sqr x))/s)
      (𝓝[>] 0) (𝓝 (V.R a D x)) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    obtain ⟨t,ht⟩ := ((L.loss_tendsto hD hx).eventually (lt_mem_nhds hb)).exists
    have hc : Continuous (fun s : ℝ => V.loss a (D - s • sqr x) x t) :=
      (L.lip_loss hx t).continuous.comp (show Continuous
        (fun s : ℝ => hD.vec - s • hx.sqr.vec) by fun_prop)
    have he : ∀ᶠ s : ℝ in 𝓝[>] 0, b < V.loss a (D - s • sqr x) x t :=
      hc.continuousWithinAt.eventually (lt_mem_nhds (by simpa using ht))
    filter_upwards [he,self_mem_nhdsWithin] with s hst hs
    have hD' := hD.sub (hx.sqr.smul s)
    simpa using hst.trans_le ((L.loss_le_R hD' hx t).trans (L.R_forward hD' hx hs))
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (L.R_backward hD hx hs).trans_lt hb

/-- Right derivative travelling in the negative direction. -/
lemma deriv_backward (hD : Herm A D) (hx : Column A x) (t : ℝ) :
    HasDerivWithinAt (fun s : ℝ => V.v (D - s • sqr x))
      (-(V.R a (D - t • sqr x) x)) (Ici t) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have ht : Tendsto (fun s => s - t) (𝓝[Ici t \ {t}] t) (𝓝[>] 0) := by
    have h : MapsTo (fun s => s - t) (Ici t \ {t}) (Ioi 0) :=
      fun _ hs => sub_pos.mpr (lt_of_le_of_ne hs.1 (Ne.symm hs.2))
    simpa using! ((continuous_id.sub continuous_const).continuousWithinAt (x := t) :
      ContinuousWithinAt (fun s => s - t) _ t).tendsto_nhdsWithin h
  refine (((L.tendsto_backward (hD.sub (hx.sqr.smul t)) hx).neg).comp ht).congr ?_
  intro s
  dsimp only [Function.comp_apply]
  rw [slope_def_field, sub_sub, sub_smul, add_sub_cancel, ← neg_div, neg_sub]

end Laws

end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
