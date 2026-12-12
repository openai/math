module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Tight
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.DualBound
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.VolumeLimit

/-!
# Complementarity at infinity
-/

@[expose] public noncomputable section

open Function Filter OAI.NumberTheory.Transcendence.Tensor
open Matrix hiding vec
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open TensorBound
open TensorBound.Cross (led trail)
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] {a : ℝ}

namespace Gen.Thread
variable {g : Gen (X ⊕ Y)}

lemma row_equiv {f : Gen X} (t : f.Thread a) (e : Y ≃ X) :
    (f.rows _ e.injective).Thread a :=
  t.rows _ _ (Fintype.card_congr e)

lemma trail_fee_le (t : g.Thread a) (b : VolumeData) {k : ℝ} (hk : 0 < k) :
    (Fintype.card Y : ℝ) * (trail g.shadow).fee b.flip k ≤
      (led g).total b +
      Fintype.card (X ⊕ Y) * (4 * (a + g.portLayout.rad + b.t) +
        (far g.portLayout k - k) * Real.log (Fintype.card (X ⊕ Y))) :=
  ge_of_tendsto ((Gen.tends_total ..).add_const _)
    ((eventually_gt_atTop 0).mono (fun _ hh => Cross.complementary g b t hh hk))

lemma led_fee_le (t : g.Thread a) (b : VolumeData) {k : ℝ} (hk : 0 < k) :
    (Fintype.card X : ℝ) * (led g).fee b k ≤
      (trail g.shadow).total b.flip +
      Fintype.card (X ⊕ Y) * (4 * (a + g.portLayout.rad + b.t) +
        (far g.portLayout k - k) * Real.log (Fintype.card (X ⊕ Y))) := by
  have h := (t.shadow.row_equiv (Equiv.sumComm Y X)).trail_fee_le b.flip hk

  change _ * (led g.shadow.shadow).fee _ _ ≤ _ at h
  rw [shadow_shadow,VolumeData.flip_flip,Fintype.card_congr (Equiv.sumComm Y X)] at h
  exact h

/-- Opposite, conjugate, complementary total volumes agree
up to an extensive error on integral resources. -/
theorem complements (t : g.Thread a) (b : VolumeData) :
    |(led g).total b - (trail g.shadow).total b.flip| ≤
      Fintype.card (X ⊕ Y) * (4 * (a + g.portLayout.rad + b.t)) := by
  have l := (((tends_far g.portLayout).mul_const (Real.log (Fintype.card (X ⊕ Y)))).const_add
    (4 * (a + g.portLayout.rad + b.t))).const_mul (Fintype.card (X ⊕ Y) : ℝ)
  rw [zero_mul,add_zero] at l
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add']
    exact le_of_tendsto_of_tendsto (Gen.tends_total ..) (l.const_add _)
      ((eventually_gt_atTop 0).mono (fun _ hk => t.led_fee_le b hk))
  · rw [sub_le_iff_le_add']
    exact le_of_tendsto_of_tendsto (Gen.tends_total ..) (l.const_add _)
      ((eventually_gt_atTop 0).mono (fun _ hk => t.trail_fee_le b hk))

theorem total_near {f : Gen X} (t : f.Thread a) (b : VolumeData) :
    |f.total b| ≤ Fintype.card X * (4 * (a + f.portLayout.rad + b.t)) := by
  have h := (t.row_equiv (Equiv.sumEmpty X Empty)).complements b
  rw [Gen.total_empty (X := Empty),sub_zero,Fintype.card_congr (Equiv.sumEmpty X Empty)] at h
  exact h
