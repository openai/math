module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Frame
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Identification of derivatives by the finite step law

Here we treat not just the volume itself, but derivatives in the active
block of a frame, and even limits of frames with bounded envelope.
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

/-- A family of frames with convergent volume and fixed-probe losses. -/
structure LimFrame (A : StarSubalgebra ℝ (Mat n)) (a : ℝ) (V : Volume n)
    (ι : Type) [Fintype ι] where
  σ : Type
  F : σ → Frame A ι
  l : Filter σ
  [ne : l.NeBot]
  f : space A ι → ℝ
  loss : space A ι → (ι → Mat n) → ℝ → ℝ
  eval_lim (d) : Tendsto (fun i => (F i).eval V d) l (𝓝 (f d))
  loss_lim (d) {x : ι → Mat n} (hx : Column A x) (t) :
    Tendsto (fun i => (F i).loss V a d x t) l (𝓝 (loss d x t))
  bound (d) : ∃ C, ∀ᶠ i in l, envelope a ((F i).apply d).val ≤ C
  cont {x : ι → Mat n} (hx : Column A x) (t) : Continuous (fun d => loss d x t)

attribute [instance] LimFrame.ne

namespace LimFrame

variable (B : LimFrame A a V ι) (L : Laws A a V) {d : space A ι}

include L

lemma loss_zero (d : space A ι) {t : ℝ} (ht : 0 ≤ t) : B.loss d 0 t = 0 := by
  apply tendsto_nhds_unique_of_eventuallyEq (B.loss_lim d Column.zero t) tendsto_const_nhds
  refine Eventually.of_forall fun i => ?_
  change (B.F i).loss V a d 0 t = 0
  rw [Frame.loss, show (Sum.elim 0 0 : ι ⊕ (B.F i).κ → Mat n) = 0 from funext (by rintro (i|i) <;> rfl)]
  exact L.loss_zero (herm _) ht

private def slope (d H : space A ι) (ε : ℝ) :=
  (B.f (d + ε • H) - B.f d) / ε

omit L in
private lemma slope_lim (hf : DifferentiableAt ℝ B.f d) (H : space A ι) :
    Tendsto (B.slope d H) (𝓝[>] 0) (𝓝 (fderiv ℝ B.f d H)) := by
  have hd : HasDerivAt (fun ε : ℝ => d + ε • H) H 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const H).const_add d
  have hf' : HasFDerivAt B.f (fderiv ℝ B.f d) (d + (0:ℝ) • H) := by simpa using hf.hasFDerivAt
  have h := hasDerivAt_iff_tendsto_slope.mp (hf'.comp_hasDerivAt _ hd)
  refine (h.mono_left (nhdsWithin_mono _ fun ε hε => (show 0 < ε from hε).ne')).congr ?_
  exact fun ε => by simp [slope, slope_def_field]

private lemma same (hf : DifferentiableAt ℝ B.f d) {H J : space A ι} (h : Same H.val J.val) :
    fderiv ℝ B.f d H = fderiv ℝ B.f d J := by
  refine tendsto_nhds_unique_of_eventuallyEq (B.slope_lim hf H) (B.slope_lim hf J)
    (Eventually.of_forall fun ε => ?_)
  have hh : B.f (d + ε • H) = B.f (d + ε • J) := by
    apply tendsto_nhds_unique_of_eventuallyEq (B.eval_lim _) (B.eval_lim _)
    refine Eventually.of_forall fun i => ?_
    exact L.congr (herm ((B.F i).apply (d + ε • H))) (herm ((B.F i).apply (d + ε • J)))
      ((B.F i).same ((Same.refl _).add (h.smul ε)))
  rw [slope, slope, hh]

variable {r : ℝ}

omit L in
private lemma rearr {k : ℕ} {w : Fin k → ℝ} {t t' ε r m C p q z u : ℝ}
    {v : Fin k → ℝ} (ht : t' + ∑ j, w j = t) (he : 0 < ε) (hr : 0 < r)
    (hC : m ≤ C)
    (h : ε * p ≤ ε * q + (∑ j, w j * v j) + ε * r * m) :
    t'/ε * u - q ≤ (t/ε * z - p) + t' * ((u-z)/ε) + (∑ j, w j * ((v j-z)/ε)) + r*C := by
  simp only [← mul_div_assoc, mul_sub, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [← ht]
  field_simp
  linarith [mul_le_mul_of_nonneg_left hC (mul_pos he hr).le]

private lemma frequent (S : Step A a V x y r) (hr : 0 < r) (hx : Column A x) (hy : Column A y)
    {C : ℝ} (hC : ∀ᶠ i in B.l, envelope a ((B.F i).apply d).val ≤ C) (T : ℝ) :
    ∃ᶠ ε : ℝ in 𝓝[>] 0,
      B.loss (d + ε • S.herm_H.vec) y T ≤
        B.loss d x (S.t/ε) + S.t' * B.slope d S.herm_H.vec ε +
        (∑ j, S.w j * B.slope d (S.herm_J j).vec ε) + r*C := by
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ T ≤ S.t'/ε := by
    have h : Continuous (fun ε => T * ε) := continuous_const.mul continuous_id
    filter_upwards [self_mem_nhdsWithin, (h.continuousWithinAt (x := 0)).eventually
      (gt_mem_nhds (by simpa using S.t'_pos))] with ε he ht
    exact ⟨he, (le_div_iff₀ he).mpr ht.le⟩
  apply (S.bound.and_eventually he).mono
  rintro ε ⟨hb,he,hT⟩
  let dH := d + ε • S.herm_H.vec
  let dJ j := d + ε • (S.herm_J j).vec
  let δ (e) (i) := ((B.F i).eval V (d + ε • e) - (B.F i).eval V d) / ε
  have hδ (e) : Tendsto (δ e) B.l (𝓝 (B.slope d e ε)) :=
    ((B.eval_lim _).sub (B.eval_lim _)).div_const _
  refine le_of_tendsto_of_tendsto (B.loss_lim dH hy T)
    ((((B.loss_lim d hx (S.t/ε)).add ((hδ S.herm_H.vec).const_mul S.t')).add
      (tendsto_finsetSum Finset.univ fun j _ => (hδ (S.herm_J j).vec).const_mul (S.w j))).add_const (r*C)) ?_
  filter_upwards [hC] with i hi
  let F := B.F i
  specialize hb (F.apply d).val (herm _)
  have sh : (F.apply d).val + ε • attach S.H 0 0 = (F.apply dH).val :=
    (F.shift d S.herm_H.vec ε).symm
  have sj (j) : (F.apply d).val + ε • attach (S.J j) 0 0 = (F.apply (dJ j)).val :=
    (F.shift d (S.herm_J j).vec ε).symm
  simp only [sh, sj] at hb
  exact (L.loss_mono (herm (F.apply dH)) hy.pad hT).trans
    (rearr (z := F.eval V d) (u := F.eval V dH) (v := fun j => F.eval V (dJ j))
      S.mass he hr hi hb)

private lemma derivative_bound (hf : DifferentiableAt ℝ B.f d)
    (S : Step A a V x y r) (hx : Column A x) (hy : Column A y) :
    S.t' * fderiv ℝ B.f d S.herm_H.vec +
      (∑ j, S.w j * fderiv ℝ B.f d (S.herm_J j).vec) ≤
      fderiv ℝ B.f d hy.sqr.vec - fderiv ℝ B.f d hx.sqr.vec + ‖fderiv ℝ B.f d‖ * r := by
  obtain ⟨E,hE,hEr,hS⟩ := S.mean
  have hh : Same
      (S.t' • S.herm_H.vec + ∑ j, S.w j • (S.herm_J j).vec).val
      (hy.sqr.vec - hx.sqr.vec + hE.vec).val := by simpa using hS
  have de := B.same L hf hh
  simp only [map_add, map_smul, map_sum, map_sub, smul_eq_mul] at de
  rw [de]
  exact add_le_add le_rfl <| (le_abs_self _).trans
    (((fderiv ℝ B.f d).le_opNorm hE.vec).trans
      (mul_le_mul_of_nonneg_left hEr (norm_nonneg _)))

private def deficit (d : space A ι) (b : ℝ) (x : ι → Mat n) : Prop :=
  ∀ (hx : Column A x) (t : ℝ), 0 < t →
    B.loss d x t ≤ fderiv ℝ B.f d hx.sqr.vec + b

private lemma step_one (hf : DifferentiableAt ℝ B.f d) {b}
    (i : ι) (hx : Column A x) (he : ∀ j ≠ i, x j = y j) (hb : B.deficit d b x) :
    B.deficit d b y := by
  intro hy t _
  obtain ⟨C,hC⟩ := B.bound d
  let D := fderiv ℝ B.f d
  have hr : Tendsto (fun r => D hy.sqr.vec + b + (‖D‖*r + r*C))
      (𝓝[>] 0) (𝓝 (D hy.sqr.vec + b)) := by
    have h : Continuous (fun r => D hy.sqr.vec + b + (‖D‖*r + r*C)) := by fun_prop
    simpa [ContinuousWithinAt] using h.continuousWithinAt (x := 0) (s := Ioi 0)
  apply ge_of_tendsto hr
  filter_upwards [self_mem_nhdsWithin] with r hr'
  obtain ⟨S⟩ := L.step i x y hx hy he r hr'
  have hh : B.loss d y t ≤ D hx.sqr.vec + b + S.t' * D S.herm_H.vec +
      (∑ j, S.w j * D (S.herm_J j).vec) + r*C := by
    have h : Tendsto (fun ε : ℝ => d + ε • S.herm_H.vec) (𝓝[>] 0) (𝓝 d) := by
      have h : Continuous (fun ε : ℝ => d + ε • S.herm_H.vec) := by fun_prop
      simpa [ContinuousWithinAt] using h.continuousWithinAt (x := 0) (s := Ioi 0)
    refine le_of_tendsto_of_tendsto_of_frequently (((B.cont hy t).tendsto d).comp h)
      ((((B.slope_lim hf S.herm_H.vec).const_mul S.t').const_add (D hx.sqr.vec + b) |>.add
        (tendsto_finsetSum Finset.univ fun j _ => (B.slope_lim hf (S.herm_J j).vec).const_mul (S.w j)))
        |>.add_const (r*C)) ?_
    apply ((B.frequent L S hr' hx hy hC t).and_eventually (eventually_mem_nhdsWithin)).mono
    rintro ε ⟨he,hε⟩
    exact he.trans (add_le_add (add_le_add (add_le_add (hb hx _ (div_pos S.t_pos hε)) le_rfl)
      le_rfl) le_rfl)
  refine hh.trans ?_
  dsimp [D]
  linarith only [B.derivative_bound L hf S hx hy]

private lemma propagate (hf : DifferentiableAt ℝ B.f d) {b}
    (hx : Column A x) (hy : Column A y) (hb : B.deficit d b x) : B.deficit d b y := by
  classical
  let z (s : Finset ι) (j : ι) := if j ∈ s then y j else x j
  have H (s : Finset ι) : B.deficit d b (z s) := by
    induction s using Finset.induction_on with
    | empty => simpa [z] using hb
    | insert i s hi ih =>
      refine B.step_one L hf i ?_ ?_ ih
      · intro j; dsimp [z]; split
        · exact hy _
        · exact hx _
      · intro j hj; simp [z,hj]
  simpa [z] using H Finset.univ

private lemma deficit_zero (b : ℝ) : B.deficit d b 0 ↔ 0 ≤ b := by
  unfold deficit
  have h0 : (Column.zero (A := A) (ι := ι)).sqr.vec = 0 := by
    apply Subtype.ext
    exact sqr_zero
  simp only [h0, map_zero, zero_add]
  constructor
  · intro h; simpa [B.loss_zero L d zero_le_one] using h Column.zero 1 one_pos
  · intro hb _ t ht; rwa [B.loss_zero L d ht.le]

/-- Identification of derivatives: at differentiability points, the
derivative along a column square is exactly the supremum of its loss. -/
theorem isLUB (hf : DifferentiableAt ℝ B.f d) (hx : Column A x) :
    IsLUB (B.loss d x '' Ioi 0) (fderiv ℝ B.f d hx.sqr.vec) := by
  constructor
  · rintro _ ⟨t, ht, rfl⟩
    simpa using B.propagate L hf Column.zero hx ((B.deficit_zero L 0).mpr le_rfl) hx t ht
  · intro b hb
    rw [← sub_nonneg, ← B.deficit_zero (d := d) L]
    apply B.propagate L hf hx Column.zero
    intro _ t ht
    rw [add_sub_cancel]
    exact hb ⟨_,ht,rfl⟩

end LimFrame

private def const_frame (L : Laws A a V) (F : Frame A ι) : LimFrame A a V ι where
  σ := Unit
  F := fun _ => F
  l := pure ()
  f := F.eval V
  loss := F.loss V a
  eval_lim _ := tendsto_const_nhds
  loss_lim _ _ _ _ := tendsto_const_nhds
  bound _ := ⟨_,Eventually.of_forall fun _ => le_rfl⟩
  cont hx t := (L.lip_loss hx.pad t).continuous.comp F.lip_apply.continuous

theorem Frame.isLUB (L : Laws A a V) (F : Frame A ι) {d}
    (hf : DifferentiableAt ℝ (F.eval V) d) (hx : Column A x) :
    IsLUB (F.loss V a d x '' Ioi 0) (fderiv ℝ (F.eval V) d hx.sqr.vec) :=
  (const_frame L F).isLUB L hf hx

theorem Laws.isLUB (L : Laws A a V) {d : space A ι}
    (hf : DifferentiableAt ℝ (fun e : space A ι => V.v e.val) d) (hx : Column A x) :
    IsLUB (V.loss a d.val x '' Ioi 0) (fderiv ℝ (fun e : space A ι => V.v e.val) d hx.sqr.vec) := by
  rw [← funext (Frame.loss_null L d hx)]
  rw [← funext (Frame.eval_null (ι := ι) L)] at hf ⊢
  exact Frame.isLUB L _ hf hx

end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
