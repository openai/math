module
public import OAI.NumberTheory.RankCircuits.Grid.Clears

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.RankCircuits.Square.Uke
set_option synthInstance.maxSize 4096

open NSA NF

/-- Laws on integral matrices. -/
structure Sound (k : NF) (I : NSA.Obj.{0}) [HFinite I] (R : Type*) [Ring R] where
  play : k.mat I I → R
  add {A B} : OK A → OK B → play (A+B) = play A + play B
  mul {A B} : OK A → OK B → play (A*B) = play A * play B

namespace Sound

variable {k : NF} {I : NSA.Obj.{0}} [f : HFinite I] {R : Type*} [Ring R]
variable (s : Sound k I R) {A B : k.mat I I} {c d : k.K}

abbrev root (c : k.K) := s.play (scalar I c)

omit [HFinite I] in
theorem ok {c : k.K} (h : Whole c) : OK (scalar I c) := by
  standardize with h; exact integral_one.smul h

theorem act (hc : Whole c) (ha : OK A) :
    s.root c * s.play A = s.play (c • A) := by
  rw [← s.mul (ok hc) ha, show scalar I c * A = c • A by
    standardize with f; let := Fintype.ofFinite I; simp]

theorem center (hc : Whole c) (ha : OK A) : Commute (s.root c) (s.play A) := by
  rw [Commute, SemiconjBy,s.act hc ha, ← s.mul ha (ok hc),
    show A * scalar I c = c • A by standardize with f; let := Fintype.ofFinite I; simp]

theorem root_mul (hc : Whole c) (hd : Whole d) :
    s.root (c*d) = s.root c * s.root d := by
  rw [s.act hc (ok hd)]
  exact congrArg s.play (by standardize; exact mul_smul ..)

/-- Apply to fraction via some denominator acting as unit. -/
def Strike (A : k.mat I I) (x : R) : Prop :=
  ∃ c : k.K, Whole c ∧ OK (c • A) ∧ IsUnit (s.root c) ∧ s.root c * x = s.play (c • A)

namespace Strike
variable {s} {x y : R}

theorem clear (a : s.Strike A x) (hd : Whole d) (i : OK (d • A)) :
    s.root d * x = s.play (d • A) := by
  obtain ⟨c,hc,j,u,e⟩ := a
  apply u.mul_right_inj.mp
  rw [(s.center hc (ok hd)).left_comm,e,s.act hd j,s.act hc i]
  exact congrArg _ (by standardize; exact smul_comm ..)

theorem unique (a : s.Strike A x) (b : s.Strike A y) : x = y := by
  obtain ⟨_,h,i,u,e⟩ := a
  exact u.mul_right_inj.mp (e.trans (b.clear h i).symm)

theorem eq_play (a : s.Strike A x) (h : OK A) : x = s.play A := by
  obtain ⟨_,d,_,u,e⟩ := a
  exact u.mul_right_inj.mp (e.trans (s.act d h).symm)

theorem mul (a : s.Strike A x) (b : s.Strike B y) :
    s.Strike (A*B) (x*y) := by
  obtain ⟨c,h,i,u,e⟩ := a
  obtain ⟨d,h',j,v,g⟩ := b
  have p : (d*c) • (A*B) = (c • A) * (d • B) := by
    standardize with f; let := Fintype.ofFinite I; simp [mul_smul]
  refine ⟨d*c, by standardize with h h'; exact h'.mul h, ?_, ?_, ?_⟩
  · rw [p]
    standardize with f i j; let := Fintype.ofFinite I; exact i.mul j
  · rw [s.root_mul h' h]; exact v.mul u
  · rw [s.root_mul h' h,mul_assoc,← mul_assoc _ x y,e,
      (s.center h' i).left_comm,g,p,s.mul i j]

theorem add (a : s.Strike A x) (b : s.Strike B y) :
    s.Strike (A+B) (x+y) := by
  obtain ⟨c,h,i,u,_⟩ := id a
  obtain ⟨d,h',j,v,_⟩ := id b
  have n : Whole (d*c) := by standardize with h h'; exact h'.mul h
  have i' : OK ((d*c) • A) := by
    standardize with h' i; rw [mul_smul]; exact i.smul h'
  have j' : OK ((d*c) • B) := by
    standardize with h j; rw [mul_comm,mul_smul]; exact j.smul h
  refine ⟨d*c,n, ?_, ?_, ?_⟩
  · standardize with i' j'; rw [smul_add]; exact i'.add j'
  · rw [s.root_mul h' h]; exact v.mul u
  · rw [mul_add,a.clear n i', b.clear n j',←s.add i' j']
    exact congrArg _ (by standardize; rw [smul_add])

end Strike
end Sound

end OAI.NumberTheory.RankCircuits.Square.Uke
