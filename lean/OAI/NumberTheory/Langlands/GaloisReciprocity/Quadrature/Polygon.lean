module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature.Blend

/-!
# Consecutive positive weights

For a single competitor, sharp length. Use the same polygon as
in P8 rigidity; center it by rotation. For d the first beyond
a half turn (d=1 if the angle itself is a half turn), in the non-half-turn case the two
endpoints are the only points with strictly negative centered
cosine. Thus we can take symmetric positive weights.
-/

@[expose] public section

noncomputable section

open Function
open scoped BigOperators ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature


private theorem balance {J : Type} [Fintype J] [Nonempty J] (c : J → ℝ)
    (h : (∀ j, c j = 0) ∨ ((∃ j, 0 < c j) ∧ (∃ j, c j < 0))) :
    ∃ a : Blend J, (∀ i j, c i = c j → a.w i = a.w j) ∧
      ∑ j, a.w j * c j = 0 := by
  rcases h with h | ⟨⟨i,hi⟩,⟨k,hk⟩⟩
  · exact ⟨.uniform J, fun _ _ _ => rfl, by simp [h]⟩
  let p j := if 0 < c j then c j else 0
  let q j := if 0 < c j then 0 else -c j
  let P := ∑ j, p j
  let Q := ∑ j, q j
  have hp : 0 < P := Finset.sum_pos'
    (by intro j _; dsimp [p]; split_ifs <;> linarith)
    ⟨i,Finset.mem_univ _, by simp [p,hi]⟩
  have hq : 0 < Q := Finset.sum_pos'
    (by intro j _; dsimp [q]; split_ifs <;> linarith)
    ⟨k,Finset.mem_univ _, by simpa [q,not_lt.mpr hk.le] using hk⟩
  let w j := if 0 < c j then Q else P
  have hw (j) : 0 < w j := by dsimp [w]; split_ifs <;> assumption
  refine ⟨Blend.normalize hw, fun i j e => ?_, ?_⟩
  · simp [Blend.normalize,w,e]

  have eq (j) : (Blend.normalize hw).w j * c j =
      (∑ i, w i)⁻¹ * (Q * p j - P * q j) := by
    simp only [Blend.normalize,w,p,q]
    split_ifs <;> ring
  simp only [eq,← Finset.mul_sum,Finset.sum_sub_distrib]
  change _ * (Q * P - P * Q) = 0
  ring

open Real

def angle (z : Circle) := |(z:ℂ).arg|

theorem angle_le (z : Circle) : angle z ≤ π := Complex.abs_arg_le_pi _

theorem angle_pos {z : Circle} (h : z ≠ 1) : 0 < angle z := by
  refine abs_pos.mpr fun e => h ?_
  rw [← Circle.exp_arg z,e,Circle.exp_zero]

/-- Least degree for positive coefficients. -/
def degree (z : Circle) : ℕ :=
  if angle z = π then 1 else ⌊π / angle z⌋₊ + 1

theorem degree_pos (z : Circle) : 0 < degree z := by
  unfold degree; split <;> omega

theorem degree_le (z : Circle) : (degree z : ℝ) ≤ π / angle z + 1 := by
  have : 0 ≤ π / angle z := div_nonneg pi_pos.le (abs_nonneg _)
  unfold degree; split
  · push_cast; linarith
  · exact_mod_cast add_le_add_left (Nat.floor_le this) 1

namespace Polygon

variable {d : ℕ} (z : Circle)
def arg (j : Fin (d+1)) : ℝ :=
  ((j.val:ℝ) - d/2) * (z:ℂ).arg

theorem arg_rev (j : Fin (d+1)) : arg z j.rev = -arg z j := by
  simp only [arg, Fin.val_rev,Nat.cast_sub (by omega : j.val + 1 ≤ d+1)]
  push_cast
  ring


theorem arg_abs (j : Fin (d+1)) :
    |arg z j| = |(j.val:ℝ)-d/2| * angle z :=
  abs_mul ..

theorem zero_iff (w : Fin (d+1) → ℝ) :
    pulse w consecutive z = 0 ↔
      (∑ j, w j * cos (arg z j) = 0) ∧ (∑ j, w j * sin (arg z j) = 0) := by
  let r := -(d:ℝ)/2 * (z:ℂ).arg
  have exp (j : Fin (d+1)) :
      z ^ j.val * Circle.exp r = Circle.exp (arg z j) := by
    rw [show arg z j = j.val * (z:ℂ).arg + r by unfold arg r; ring,
      Circle.exp_add, Circle.exp_natCast_mul, Circle.exp_arg]
  have rot : pulse w consecutive z * (Circle.exp r : ℂ) =
      ∑ j, (w j : ℂ) * Circle.exp (arg z j) := by
    simp only [pulse_window,Finset.sum_mul,mul_assoc,← Circle.coe_pow,
      ← Circle.coe_mul,exp]
  trans pulse w consecutive z * (Circle.exp r : ℂ) = 0
  · simp
  rw [rot,Complex.ext_iff]
  simp [Circle.coe_exp]

theorem balanced (h : (∀ j : Fin (d+1), cos (arg z j) = 0) ∨
      ((∃ j : Fin (d+1), 0 < cos (arg z j)) ∧
      (∃ j : Fin (d+1), cos (arg z j) < 0))) :
    ∃ a : Blend (Fin (d+1)), pulse a.w consecutive z = 0 := by
  obtain ⟨a,same,hc⟩ := balance _ h
  refine ⟨a,(zero_iff ..).mpr ⟨hc,?_⟩⟩

  let f j := a.w j * sin (arg z j)
  have flip (j) : f (Fin.revPerm j) = -f j := by
    change a.w j.rev * _ = _
    simp [f,same j.rev j (by rw [arg_rev,cos_neg]),arg_rev]
  have e := Equiv.sum_comp Fin.revPerm f
  simp only [flip,Finset.sum_neg_distrib] at e
  change ∑ j, f j = 0
  linarith


theorem center (d : ℕ) (ha : angle z < π ∨ d = 0) :
    ∃ j : Fin (d+1), 0 < cos (arg z j) := by
  rcases ha with ha | rfl
  · refine ⟨⟨d/2,by omega⟩,cos_pos_of_mem_Ioo (abs_lt.mp ?_)⟩
    rw [arg_abs]
    have hl : (d:ℝ) ≤ 2*(d/2:ℕ) + 1 := by exact_mod_cast (show d ≤ 2*(d/2)+1 by omega)
    have hu : 2*(d/2:ℕ) ≤ (d:ℝ) := by exact_mod_cast (show 2*(d/2) ≤ d by omega)
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (show |((d/2:ℕ):ℝ) - d/2| ≤ 1/2 from abs_le.mpr ⟨by linarith,by linarith⟩)
      (show 0 ≤ angle z from abs_nonneg _))
    linarith
  · exact ⟨0,by simp [arg]⟩

theorem single (h : z ≠ 1) :
    ∃ a : Blend (Fin (degree z + 1)), pulse a.w consecutive z = 0 := by
  have ha := angle_pos h
  rcases (angle_le z).eq_or_lt with e | e
  · rw [show degree z = 1 by simp [degree,e]]
    apply balanced
    left
    intro j
    rw [← cos_abs, arg_abs,e]
    have : j.val = 0 ∨ j.val = 1 := by omega
    convert cos_pi_div_two using 2
    rcases this with h'|h' <;> rw [h'] <;> norm_num <;> ring
  refine balanced _ (.inr ⟨center z _ (.inl e),0,?_⟩)
  have lo : π < degree z * angle z := by
    rw [← div_lt_iff₀ ha,degree,ite_eq_right e.ne]
    push_cast
    exact Nat.lt_floor_add_one _
  have up : (degree z : ℝ) * angle z ≤ π + angle z := by
    have u := mul_le_mul_of_nonneg_right (degree_le z) ha.le
    rwa [add_mul, div_mul_cancel₀ _ ha.ne', one_mul] at u
  rw [← cos_abs,arg_abs, Fin.val_zero,Nat.cast_zero,zero_sub,abs_neg,
    abs_of_nonneg (by positivity)]
  apply cos_neg_of_pi_div_two_lt_of_lt <;> linarith


theorem least (h : z ≠ 1) (a : Blend (Fin (d+1))) (zero : pulse a.w consecutive z = 0) :
    degree z ≤ d := by
  by_contra! bad
  have ha := angle_pos h
  have len : d * angle z ≤ π ∧ (angle z < π ∨ d = 0) := by
    unfold degree at bad
    split at bad
    · have : d = 0 := by omega
      simp [this,pi_pos.le]
    rename_i e
    refine ⟨(le_div_iff₀ ha).mp ?_, .inl ((angle_le z).lt_of_ne e)⟩
    exact (Nat.cast_le.mpr (Nat.le_of_lt_succ bad)).trans (Nat.floor_le (by positivity))
  obtain ⟨i,hi⟩ := center z _ len.2
  have nonneg (j : Fin (d+1)) : 0 ≤ cos (arg z j) := by
    refine cos_nonneg_of_mem_Icc (abs_le.mp ?_)
    rw [arg_abs]
    have le : (j.val:ℝ) ≤ d := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    have le' : |(j.val:ℝ)-d/2| ≤ d/2 :=
      abs_le.mpr ⟨by linarith [(Nat.cast_nonneg (α := ℝ) j.val)],by linarith⟩
    refine (mul_le_mul_of_nonneg_right le' ha.le).trans ?_
    linarith [len.1]
  apply (zero_iff .. |>.mp zero).1.not_gt
  exact Finset.sum_pos' (fun j _ => mul_nonneg (a.pos j).le (nonneg j))
    ⟨i,Finset.mem_univ _,mul_pos (a.pos i) hi⟩

end Polygon

theorem window {I : Type} (s : Finset I) (u : I → Circle) (hu : ∀ i ∈ s, u i ≠ 1)
    (d : ℕ) (hd : ∑ i ∈ s, degree (u i) ≤ d) :
    ∃ a : Blend (Fin (d+1)), ∀ i ∈ s, pulse a.w consecutive (u i) = 0 := by
  classical
  induction s using Finset.induction_on generalizing d with
  | empty => exact ⟨.uniform _,by simp⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi] at hd
    obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le
      ((Nat.le_add_right (degree (u i)) _).trans hd)
    obtain ⟨a,ha⟩ := Polygon.single _ (hu i (Finset.mem_insert_self ..))
    obtain ⟨b,hb⟩ := ih (fun j hj => hu j (Finset.mem_insert_of_mem hj)) e (by omega)
    refine ⟨a.convolution b,fun j hj => ?_⟩
    rw [Blend.pulse_convolution]
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rw [ha,zero_mul]
    · rw [hb j hj,mul_zero]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature
