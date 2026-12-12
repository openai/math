module

public import Mathlib.MeasureTheory.Integral.Average
public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Averaging
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Center

/-!
# W-center means
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates

open Filter Set
open scoped Alphabet unitInterval

variable [Digit] {ι : Type*} {B : Batch ι}

open OAI.NumberTheory.Transcendence.Schanuel.CAT MeasureTheory

variable [Arena.Facts]

namespace AverageRule

open Classical in
def disk (B : Batch ι) : AverageRule B (fun _ => Circle) where
  inhabited' _ := inferInstance
  reg := Continuous
  apply x := if h : Continuous x then wCenter ⟨x,h⟩ else x 1
  reg_const _ := continuous_const
  apply_const x := by rw [dite_eq_left continuous_const]; exact wCenter_const x
  reg_comp hx g hg :=
    (LipschitzWith.of_dist_le_mul (K := 1) (f := g) (by simpa using hg)).continuous.comp hx
  caps_apply hx hc := by rw [dite_eq_left hx]; exact Arena.caps_wCenter _ hc
  defect_apply {i} _ _ _ x y hx hy f := by
    rw [dite_eq_left hx, dite_eq_left hy]
    have hi : Integrable (fun z => Arena.defect f (x z) (y z)) circleMeasure :=
      by
        have h := (Arena.continuous_defect (A := B.arena i) f).comp (hx.prodMk hy)
        exact loop_integrable h
    obtain ⟨z, h⟩ := exists_integral_le hi
    exact ⟨z, (Arena.defect_wCenter ..).trans h⟩
  length_apply {i} _ _ x y hx hy := by
    rw [dite_eq_left hx, dite_eq_left hy, Arena.length_wCenter, Arena.length_wCenter]
    have ix := loop_integrable ((B.arena i).continuous_length.comp hx)
    have iy := loop_integrable ((B.arena i).continuous_length.comp hy)
    exact (exists_integral_le (ix.sub iy)).imp fun z h =>
      (integral_sub ix iy).symm.trans_le h

theorem disk_apply {i : ι} {X : Type} (x : C(Circle, B.arena i X)) :
    (disk B).apply x = wCenter x := dite_eq_left x.continuous

theorem disk_center {X : ι → Type} (x : ∀ i, C(Circle, B.arena i (X i))) :
    (disk B).center (fun i => x i) = fun i => wCenter (x i) :=
  funext fun _ => disk_apply _
