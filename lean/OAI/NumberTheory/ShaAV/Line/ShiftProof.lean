module

public import OAI.NumberTheory.ShaAV.Line.ShiftMetric
public import OAI.NumberTheory.ShaAV.Line.StandardLine
import OAI.NumberTheory.ShaAV.Line.Separate

/-!
# Recurrence for the translation scalar: line bundle formula
-/

public section
noncomputable section

namespace SAV

open ShiftAlgebra PV

namespace AV

variable (X : AV) [X.Standard] {Z : PV} {x y : Z → X}

lemma shift_unit (hx : Z.Reg X x) (hy : Z.Reg X y) (m : ℕ) :
    let H := fun f => Z.pull X f X.hyper
    (ratio m (H x) (H y) (H (x+y)) (H (x - m • y))).Unit
      (fun z => X.shift m (x z) (y z)) := by
  intro H
  induction m using Nat.twoStepInduction with
  | zero =>
    simp only [zero_smul, sub_zero, ratio_zero, shift]
    exact Line.Unit.one _
  | one =>
    simp only [one_smul, ratio_one, shift]
    have h := X.para_unit.comp (hx.pair hy)
    rw [X.pull_paraLine hx hy] at h
    exact h
  | more m h h' =>
    have hw := hx.sub (hy.nsmul (m+1))
    have ht := X.para_unit.comp (hw.pair hy)
    rw [X.pull_paraLine hw hy,
      show x - (m+1) • y + y = x - m • y by rw [succ_nsmul]; abel,
      show x - (m+1) • y - y = x - (m+2) • y by rw [sub_sub, ←succ_nsmul]] at ht
    rw [ratio_step m _ _ _ (H (x - m • y)) (H (x - (m+1) • y))]
    conv => enter [2,z]; rw [shift]
    exact ((h'.pow 2).div h).mul ht

variable {m : ℕ} {f h : X → ℂ}
    (hf : f ∈ X.forms m) (hh : h ∈ X.forms 1)

include hf hh

private lemma shift_mem (hx : Z.Reg X x) (hy : Z.Reg X y) :
    (fun z => X.shift m (x z) (y z) * f (x z + y z) * h (x z - m • y z)) ∈
      (Z.pull X x X.hyper ^ (m+1) * Z.pull X y X.hyper ^ (m*(m+1))).Γ := by
  have hf' := Line.comp_mem (X.forms_le_Γ _ hf) (hx.add hy)
  have hh' := Line.comp_mem (X.forms_le_Γ _ hh) (hx.sub (hy.nsmul m))
  rw [map_pow] at hf'
  rw [pow_one] at hh'
  have hs := X.shift_unit hx hy m
  dsimp only [ratio] at hs
  simp_rw [mul_assoc]
  exact hs.map (Line.mul_mem hf' hh')

private lemma shift_left (y : X) :
    (fun x => X.shift m x y * f (x+y) * h (x - m • y)) ∈ X.forms (m+1) := by
  simpa only [pull_id, pull_const, one_pow, mul_one, X.full.Γ_eq, id_eq] using
    shift_mem X hf hh (Reg.id _) (Reg.const _ _ y)

private lemma shift_right (x : X) :
    (fun y => X.shift m x y * f (x+y) * h (x - m • y)) ∈ X.forms (m*(m+1)) := by
  simpa only [pull_id, pull_const, one_pow, one_mul, X.full.Γ_eq, id_eq] using
    shift_mem X hf hh (Reg.const _ _ x) (Reg.id _)

end AV

theorem shiftLaw [MetricKit] : ShiftLaw where
  ne X _ := X.shift_ne_zero
  equivariant _ _ _ hg := hg.shift_act
  isometry X _ _ := X.weight_shift
  left X _ _ _ _ := X.shift_left
  right X _ _ _ _ := X.shift_right
  split X _ _ _ _ hf hh :=
    mem_span_mul_separate _ _ _ (X.shift_left hf hh) (X.shift_right hf hh)

end SAV
