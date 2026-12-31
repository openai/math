module

public import OAI.Geometry.Langlands.DilationRecognition
public import OAI.NumberTheory.Langlands.RankHomScore
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.PairInd
import OAI.NumberTheory.Langlands.ConeContraction

/-!
# Lamp inequalities for level sets

In the setting of `scanLamp` or `recognition`, the closed level lamp of `x` at `t` can
be tested purely with order and shifts (a lamp is ≤ that lamp iff its translate to
`[t-1,t]` is ≤ the truncation of `x` to that slab). Dually for the open level lamp.
This is useful to transport level sets. We also record compatibility
with the cone operations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Geometry.Langlands Langlands

namespace Score

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] (F : Score L)

theorem le_ge_iff_ind (a : L) (t : ℝ) :
    a ≤ F.ge t ↔ (ind a).addConst (t - 1) ≤ F ⊔ constant (t - 1) := by
  constructor
  · intro h s
    rw [ge_addConst, ge_ind, ge_sup, ge_constant]
    simp only [sub_nonpos]
    split
    · exact le_sup_right
    · split
      · exact le_sup_of_le_left (h.trans (F.ge_antitone (by linarith)))
      · exact bot_le
  · intro h
    have ht := h t
    rw [ge_addConst, ge_ind, ge_sup, ge_constant, ite_eq_right (by linarith),
      ite_eq_left (by linarith), ite_eq_right (by linarith), sup_bot_eq] at ht
    exact ht

theorem gt_le_iff_ind (t : ℝ) (a : L) :
    F.gt t ≤ a ↔ F ⊓ constant (t + 1) ≤ (ind a).addConst t := by
  constructor
  · intro h s
    rw [ge_addConst, ge_ind, ge_inf, ge_constant]
    by_cases h₁ : s ≤ t + 1
    · rw [ite_eq_left h₁, inf_top_eq]
      split
      · exact le_top
      · rw [ite_eq_left (by linarith)]
        exact (F.ge_le_gt (by linarith)).trans h
    · rw [ite_eq_right h₁, inf_bot_eq]; exact bot_le
  · intro h
    apply iSup₂_le
    intro s hs
    let u := min s (t + 1)
    have hu : t < u := lt_min hs (by linarith)
    have hu' : u ≤ t + 1 := min_le_right ..
    apply (F.ge_antitone (show u ≤ s from min_le_left ..)).trans
    have hh := h u
    rw [ge_addConst, ge_ind, ge_inf, ge_constant, ite_eq_left hu', ite_eq_right (by linarith),
      ite_eq_left (by linarith), inf_top_eq] at hh
    exact hh

end Score

theorem Score2.zero_addConst_eq {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    (t : ℝ) : (0 : Score2 L).addConst t = .constant t := by
  apply Score2.toScore_injective
  apply Score.ext
  funext s
  change ((Score.constant _).addConst _).ge s = (Score.constant _).ge s
  rw [Score.ge_addConst, Score.ge_constant, Score.ge_constant]
  simp only [sub_nonpos]

variable {X : Type*} [Lattice X] [Ranked X] [BT X] [Zero X] [LampOK X]

section

variable [Scannable X]

theorem le_scanLamp_ge (a : Lamp X) (x : X) (t : ℝ) :
    a ≤ (scanLamp X x).ge t ↔ shift a.val (t - 1) ≤ x ⊔ shift 0 (t - 1) := by
  rw [← (scanLamp X).le_iff_le, scanLamp_sup, scanLamp_shift, scanLamp_shift, scanLamp_zero,
    Score2.zero_addConst_eq, scanLamp_lamp]
  exact Score.le_ge_iff_ind ..

theorem scanLamp_gt_le (x : X) (t : ℝ) (a : Lamp X) :
    (scanLamp X x).gt t ≤ a ↔ x ⊓ shift 0 (t + 1) ≤ shift a.val t := by
  rw [← (scanLamp X).le_iff_le, scanLamp_inf, scanLamp_shift, scanLamp_shift, scanLamp_zero,
    Score2.zero_addConst_eq, scanLamp_lamp]
  exact Score.gt_le_iff_ind ..

theorem scanLamp_naturality {Y : Type*} [Lattice Y] [Ranked Y] [BT Y] [Zero Y]
    [LampOK Y] [Scannable Y] (f : X → Y) (g : RankHom (Lamp X) (Lamp Y))
    (h : ∀ a, (g a).val = f a.val) (hshift : ∀ x t, f (shift x t) = shift (f x) t)
    (hinf : ∀ x y, f (x ⊓ y) = f x ⊓ f y) (hsup : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (x : X) :
    (scanLamp Y (f x)).toScore = g.mapScore (scanLamp X x) := by
  have h0 : (0 : Y) = f 0 := by simpa using h ⊥
  have hm : Monotone f := fun a b hab =>
    inf_eq_left.mp (by rw [← hinf, inf_eq_left.mpr hab])
  apply le_antisymm
  · rw [Score.le_iff_gt]
    intro t
    rw [RankHom.gt_mapScore, scanLamp_gt_le, h, h0, ← hshift, ← hshift, ← hinf]
    exact hm ((scanLamp_gt_le ..).mp le_rfl)
  · intro t
    rw [RankHom.ge_mapScore, le_scanLamp_ge, h, h0, ← hshift, ← hshift, ← hsup]
    exact hm ((le_scanLamp_ge ..).mp le_rfl)

end

section
variable [Recognized X]

theorem le_recognition_ge (a : Lamp X) (x : X) (t : ℝ) :
    a ≤ (recognition X x).ge t ↔ shift a.val (t - 1) ≤ x ⊔ shift 0 (t - 1) :=
  le_scanLamp_ge ..

theorem recognition_gt_le (x : X) (t : ℝ) (a : Lamp X) :
    (recognition X x).gt t ≤ a ↔ x ⊓ shift 0 (t + 1) ≤ shift a.val t :=
  scanLamp_gt_le ..

end

section Cone

variable [MetricSpace X] [BTMetric X] [CAT0Cone X]

section

variable [Scannable X]

theorem scanLamp_dilate (t : ℝ) (x : X) :
    scanLamp X (dilate t x) = (scanLamp X x).scale t := by
  rw [isometry_scanLamp.dilate scanLamp_zero, Score2.dilate_eq]

theorem scanLamp_coneAdd (x y : X) :
    scanLamp X (coneAdd x y) = scanLamp X x + scanLamp X y := by
  rw [isometry_scanLamp.coneAdd scanLamp_zero, Score2.coneAdd_eq]

omit [CAT0Cone X] in
theorem pair_scanLamp (x y : X) : (scanLamp X x).pair (scanLamp X y) = pairing x y := by
  rw [← Score2.pairing_eq, isometry_scanLamp.pairing scanLamp_zero]

omit [CAT0Cone X] in
theorem pairing_lamp (a b : Lamp X) : pairing a.val b.val = rk (a ⊓ b) := by
  rw [← pair_scanLamp, scanLamp_lamp, scanLamp_lamp]
  exact Score.ind_pair_ind _ _

end

variable [Recognized X]

theorem recognition_dilate (t : ℝ) (x : X) :
    recognition X (dilate t x) = (recognition X x).scale t :=
  scanLamp_dilate ..

theorem recognition_coneAdd (x y : X) :
    recognition X (coneAdd x y) = recognition X x + recognition X y :=
  scanLamp_coneAdd ..

omit [CAT0Cone X] in
theorem pair_recognition (x y : X) :
    (recognition X x).pair (recognition X y) = pairing x y :=
  pair_scanLamp ..

theorem recognition_symm_scale (F : Score2 (Lamp X)) (t : ℝ) :
    (recognition X).symm (F.scale t) = dilate t ((recognition X).symm F) := by
  apply (recognition X).injective
  rw [OrderIso.apply_symm_apply, recognition_dilate, OrderIso.apply_symm_apply]

theorem recognition_symm_add (F G : Score2 (Lamp X)) :
    (recognition X).symm (F + G) = coneAdd ((recognition X).symm F) ((recognition X).symm G) := by
  apply (recognition X).injective
  rw [OrderIso.apply_symm_apply, recognition_coneAdd, OrderIso.apply_symm_apply,
    OrderIso.apply_symm_apply]

end Cone

end OAI.NumberTheory.Langlands
