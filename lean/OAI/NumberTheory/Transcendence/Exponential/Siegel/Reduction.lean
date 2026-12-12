module

public import OAI.NumberTheory.Transcendence.Exponential.Siegel.Family
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.Form
import OAI.NumberTheory.Transcendence.Exponential.Siegel.Inversion
import OAI.NumberTheory.Transcendence.Exponential.Siegel.ThetaBasic
import Mathlib.Analysis.Matrix.PosDef

/-!
# Weak Siegel reduction

For our purposes we only need

* real parts bounded;
* Y has lattice minimum bounded below;
* entries of Y⁻¹ bounded.

Call this `Reduced`; bounded-height sets are compact there. Reduction
only uses the generators whose theta formula we have proved.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Siegel

open Matrix
open scoped Matrix.Norms.Elementwise

variable {g : ℕ} {τ : Mat g}

lemma IsSiegel.continuousAt_H (h : IsSiegel τ) : ContinuousAt H τ :=
  continuousAt_const.mul h.analyticAt_C.continuousAt

lemma IsSiegel.qv_H (h : IsSiegel τ) (x y) :
    qv (H τ) (Sum.elim x y) = qv (Y τ) x + qv (Y τ)⁻¹ (X τ *ᵥ x + y) := by
  rw [h.H_factor, qv_pull]
  simp [qv, shear, fromBlocks_mulVec, dotProduct_block]

lemma IsSiegel.qv_vertical (h : IsSiegel τ) (y) :
    qv (H τ) (Sum.elim 0 y) = qv (Y τ)⁻¹ y := by simp [h.qv_H]

lemma ThickForm.vertical {δ : ℝ} (h : IsSiegel τ) (ht : ThickForm δ (H τ)) :
    ThickForm δ (Y τ)⁻¹ := by
  intro y hy
  rw [← h.qv_vertical, ← iv_zero, ← iv_elim]
  exact ht _ (fun e => hy (congrArg sndV e))

def Thick (τ : Mat g) : Prop := ThickForm (1/4) (Y τ)

variable [BasisBounds.{0}]

def redBound (g : ℕ) : ℝ :=
  (BasisBounds.bound (Fin g) (by norm_num : (0 : ℝ) < 1/4)).choose

lemma one_le_redBound (g : ℕ) : 1 ≤ redBound g :=
  (BasisBounds.bound (Fin g) (by norm_num : (0 : ℝ) < 1/4)).choose_spec.1

structure Reduced (τ : Mat g) : Prop where
  siegel : IsSiegel τ
  thick : Thick τ
  normX : ‖X τ‖ ≤ 1/2
  invBound : ‖(Y τ)⁻¹‖ ≤ redBound g

lemma compact_reduced (d : ℝ) : IsCompact {τ : Mat g | Reduced τ ∧ ht τ ≤ d} := by
  have hX := (isCompact_closedBall (0 : Matrix (Fin g) (Fin g) ℝ) (1/2)).inter_right isClosed_symm
  have hY := (compact_posDef (n := Fin g) (redBound g) d).inter_right (isClosed_thickForm (1/4))
  have hc : Continuous (cx (m := Fin g) (n := Fin g)) :=
    continuous_iff_continuousAt.mpr fun x => (analyticAt_cx x).continuousAt
  convert (hX.prod hY).image
    ((hc.comp continuous_fst).add (continuous_const (y := Complex.I) |>.smul (hc.comp continuous_snd))) using 1
  ext τ
  constructor
  · rintro ⟨r,hd⟩
    exact ⟨(X τ, Y τ), ⟨⟨by simpa using r.normX, r.siegel.X_symm⟩,
      ⟨r.siegel.2, r.invBound, hd⟩, r.thick⟩, XY τ⟩
  · rintro ⟨⟨x,y⟩, ⟨⟨hb,hx⟩, ⟨hy,hb',hd⟩, ht'⟩, rfl⟩
    change Reduced (cx x + Complex.I • cx y) ∧ ht (cx x + Complex.I • cx y) ≤ d
    exact ⟨⟨.of_parts hx hy, by rwa [Thick,Y_of_parts], by simpa [X_of_parts] using hb,
      by rwa [Y_of_parts]⟩, by rwa [ht,Y_of_parts]⟩

lemma thick_vertical_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ d : ℝ, 0 < d ∧ ∀ τ : Mat g, IsSiegel τ → ThickForm δ (Y τ)⁻¹ → ht τ ≤ d := by
  obtain ⟨d,hd,h⟩ := BasisBounds.det_bound (Fin g) hδ
  refine ⟨d,hd,fun τ hτ ht' => ?_⟩
  rw [ht, ← nonsing_inv_nonsing_inv _ hτ.det_unit]
  exact h _ hτ.2.inv ht'

/-- Height is bounded on the modular orbit of any compact. -/
lemma compact_orbit_height {K : Set (Mat g)} (hK : IsCompact K) (hs : ∀ τ ∈ K, IsSiegel τ) :
    ∃ d : ℝ, 0 < d ∧ ∀ τ ∈ K, ∀ P : Gamma g, ht (P.act τ) ≤ d := by
  obtain ⟨δ,hδ,h⟩ := thickForm_lower
    (hK.image_of_continuousOn (fun τ h => (hs τ h).continuousAt_H.continuousWithinAt))
    (by rintro _ ⟨τ,h,rfl⟩; exact (hs τ h).H_pos)
  obtain ⟨d,hd,h'⟩ := thick_vertical_bound (g := g) hδ
  refine ⟨d,hd,fun τ hτ P => ?_⟩
  have hp := P.siegel (hs τ hτ)
  refine h' _ hp (.vertical hp ?_)
  rw [P.H_act (hs τ hτ)]
  exact (h _ ⟨τ,hτ,rfl⟩).pull P.unit

omit [BasisBounds] in
lemma Good.orient (h : IsSiegel τ) {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U) :
    ∃ P, Good τ P ∧ ht (P.act τ) = ht τ ∧
      Y (P.act τ) = (ix ℝ U)ᵀ * Y τ * ix ℝ U ∧ ‖X (P.act τ)‖ ≤ 1/2 := by
  let P := Gamma.levi hU
  let τ' := P.act τ
  let T := -((X τ').map round)
  have h' := P.siegel h
  have hT : T.IsSymm := (h'.X_symm.map round).neg
  refine ⟨P * Gamma.shift hT, (levi h hU).trans (shift h' hT) h, ?_⟩
  rw [P.mul_act _ h, Gamma.ht_shift, Gamma.Y_shift, Gamma.X_shift]
  refine ⟨Gamma.ht_levi .., Gamma.Y_levi .., (Matrix.norm_le_iff (by norm_num)).mpr (fun i j => ?_)⟩
  simpa [T, τ', ix_apply, sub_eq_add_neg] using abs_sub_round (X τ' i j)

lemma Thick.reduce (hT : Thick τ) (h : IsSiegel τ) :
    ∃ P, Good τ P ∧ ht (P.act τ) = ht τ ∧ Reduced (P.act τ) := by
  obtain ⟨U,hU,hb⟩ :=
    (BasisBounds.bound (Fin g) (by norm_num : (0 : ℝ) < 1/4)).choose_spec.2 (Y τ) h.2 hT
  obtain ⟨P,hp,he,hY,hX⟩ := Good.orient h hU
  exact ⟨P,hp,he,P.siegel h,by rw [Thick,hY]; exact ThickForm.pull hT hU,hX,by rw [hY]; exact hb⟩

omit [BasisBounds] in
lemma improve (h : IsSiegel τ) (hT : ¬Thick τ) :
    ∃ P, Good τ P ∧ 2 * ht τ ≤ ht (P.act τ) := by
  obtain ⟨v,hv,hq⟩ := not_thickForm.mp hT
  obtain ⟨U,hU,i,hi⟩ := short_diag h.2 hv
  obtain ⟨P,hp,he,hY,hX⟩ := Good.orient h hU
  have h' := P.siegel h
  have hnorm : ‖P.act τ i i‖ ^ 2 ≤ (1/2 : ℝ) := by
    have hx : |(P.act τ i i).re| ≤ 1/2 :=
      (X (P.act τ)).norm_entry_le_entrywise_sup_norm.trans hX
    rw [← hY] at hi
    have hy : |(P.act τ i i).im| ≤ 1/4 := by
      rw [← Y_apply, abs_of_pos h'.2.diag_pos]
      exact hi.trans hq.le
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    linarith [sq_le_sq.mpr (hx.trans (le_abs_self _)), sq_le_sq.mpr (hy.trans (le_abs_self _))]
  refine ⟨_, hp.trans (Good.flip i h') h, ?_⟩
  rw [← he, P.mul_act _ h, Gamma.ht_flip i h', ← mul_assoc]
  exact mul_le_of_le_one_left ((Gamma.flip i).siegel h').ht_pos.le (by linarith)

lemma IsSiegel.reduce (h : IsSiegel τ) : ∃ P, Good τ P ∧ Reduced (P.act τ) := by
  let S := {t | ∃ P, Good τ P ∧ ht (P.act τ) = t}
  have hs : ht τ ∈ S := ⟨1, Good.one _, by simp⟩
  have hb : BddAbove S := by
    obtain ⟨d,_,hd⟩ := compact_orbit_height (K := {τ}) isCompact_singleton (by simpa)
    exact ⟨d, by rintro _ ⟨P,_,rfl⟩; exact hd τ rfl P⟩
  have hpos := h.ht_pos.trans_le (le_csSup hb hs)
  obtain ⟨_, ⟨P,hp,rfl⟩, hmax⟩ := exists_lt_of_lt_csSup ⟨_,hs⟩ (half_lt_self hpos)
  have hT : Thick (P.act τ) := by
    by_contra hT
    obtain ⟨Q,hq,hi⟩ := improve (P.siegel h) hT
    rw [← P.mul_act Q h] at hi
    linarith [le_csSup hb (show ht ((P * Q).act τ) ∈ S from ⟨_, hp.trans hq h, rfl⟩)]
  obtain ⟨Q,hq,_,hr⟩ := hT.reduce (P.siegel h)
  exact ⟨_, hp.trans hq h, by rwa [P.mul_act Q h]⟩

omit [BasisBounds] in
lemma multiplier_one (h : IsSiegel τ) {s : ℝ} (hs : 0 ≤ s) (he : ht τ = s ^ 4 * ht τ) :
    s = 1 := by
  exact (pow_left_strictMonoOn₀ (by decide : 4 ≠ 0)).injOn hs zero_le_one
    (mul_right_cancel₀ h.ht_pos.ne' (he.symm.trans (by simp)))

/-- Uniform estimate for automorphy multipliers. -/
lemma multiplier_bound {K : Set (Mat g)} (hK : IsCompact K) (hs : ∀ τ ∈ K, IsSiegel τ) :
    ∃ d : ℝ, 0 < d ∧ ∀ τ ∈ K, ∀ (P : Gamma g) s, ht (P.act τ) = s ^ 4 * ht τ → s ≤ d := by
  obtain ⟨b,hb,h⟩ := compact_orbit_height hK hs
  obtain ⟨c,hc,h'⟩ := compact_pos hK continuous_ht.continuousOn (fun τ hτ => (hs τ hτ).ht_pos)
  refine ⟨max 1 (b/c), by positivity, fun τ hτ P s he => ?_⟩
  rcases le_total s 1 with h1|h1
  · exact le_max_of_le_left h1
  refine le_max_of_le_right ((le_self_pow₀ h1 (by decide : 4 ≠ 0)).trans ?_)
  rw [le_div_iff₀ hc]
  exact (mul_le_mul_of_nonneg_left (h' τ hτ) (by positivity)).trans (he ▸ h τ hτ P)

lemma short_cusp {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, ∀ τ : Mat g, Reduced τ → d < ht τ →
      ∃ v : Idx g → ℤ, v ≠ 0 ∧ qv (H τ) (iv ℝ v) < ε ∧
        ThickForm (qv (H τ) (iv ℝ v)) (H τ) := by
  obtain ⟨d,_,hd⟩ := thick_vertical_bound (g := g) hε
  refine ⟨d,fun τ r h => ?_⟩
  exact short_of_not r.siegel.H_pos (fun ht => h.not_ge (hd τ r.siegel (ht.vertical r.siegel)))

end OAI.NumberTheory.Transcendence.Exponential.Siegel
