module

public import OAI.NumberTheory.RankCircuits.XL.EC.Ore

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

open Reef

variable {K : Type*} [Field K] {E : WeierstrassCurve K} {P : Pt E}

theorem turn_twice (h : 5 • P = 0) : 2 • (2 • P) = -P := by
  rwa [← add_eq_zero_iff_eq_neg,smul_smul,← succ_nsmul]

theorem turn_ne (p : P ≠ 0) (h : 5 • P = 0) : 2 • P ≠ 0 := by
  intro e
  exact p (by simpa [e] using (turn_twice h).symm)

theorem turn_apart (p : P ≠ 0) (h : 5 • P = 0) : P.x ≠ (2 • P).x := by
  have d := turn_twice h
  apply (Pt.x_eq_iff p (turn_ne p h)).not.mpr
  rintro (e|e)
  · apply p; rw [two_smul] at e; exact (add_eq_left).mp e.symm
  · apply turn_ne p h
    rw [← neg_eq_iff_eq_neg] at e
    rw [← e,smul_neg,← e,neg_neg] at d
    rwa [two_smul,add_eq_zero_iff_eq_neg]

theorem reverse_twice [E.IsShortNF] (p : P ≠ 0) (h : 5 • P = 0) :
    Twice E.a₄ E.a₆ (2 • P).x P.x := by
  simpa only [turn_twice h,Pt.x_neg] using twice_of_point (turn_ne p h)
    (by rw [turn_twice h]; exact neg_ne_zero.mpr p)

theorem of_twice [CharZero K] [E.IsShortNF] (p : P ≠ 0)
    {z : K} (u : Twice E.a₄ E.a₆ P.x z) :
    2 • P ≠ 0 ∧ (2 • P).x = z := by
  have h : P.y ≠ 0 := by
    intro e
    have g := Pt.gradient p
    simp [Pt.dx,Pt.dy,e] at g
    unfold Twice at u
    kron_ideal [u,e,g,seqn p]
  have d : P.dy ≠ 0 := by simp [Pt.dy,h]
  have ne : 2 • P ≠ 0 := by rwa [two_smul,Ne,← Pt.dy_eq_zero_iff p]
  have v := twice_of_point p ne
  refine ⟨ne,?_⟩
  unfold Twice at u v
  rw [← seqn p] at u v
  exact mul_left_cancel₀ (by norm_num : (4 : K) ≠ 0)
    (mul_right_cancel₀ (pow_ne_zero _ h) (v.symm.trans u))

theorem five_of_turn [CharZero K] [E.IsShortNF] (p : P ≠ 0)
    {z : K} (ne : P.x ≠ z) (u : Twice E.a₄ E.a₆ P.x z) (v : Twice E.a₄ E.a₆ z P.x) :
    5 • P = 0 := by
  obtain ⟨q,rfl⟩ := of_twice p u
  obtain ⟨r,x⟩ := of_twice q v
  rcases (Pt.x_eq_iff r p).mp x with e|e
  · exfalso
    apply (Pt.x_eq_iff p q).not.mp ne
    right
    have w := (sub_eq_zero.mpr e)
    rw [← add_eq_zero_iff_eq_neg]
    convert w using 1; abel
  · rwa [← add_eq_zero_iff_eq_neg,smul_smul,← succ_nsmul] at e
