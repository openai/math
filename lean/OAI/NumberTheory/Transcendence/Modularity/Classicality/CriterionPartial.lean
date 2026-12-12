module

public import OAI.NumberTheory.Transcendence.Modularity.Classicality.CriterionRelation
import OAI.NumberTheory.Transcendence.Modularity.Classicality.CriterionFree
public import Mathlib.RingTheory.Derivation.Basic

/-!
# Partial derivatives of a minimal relation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open UpperHalfPlane ModularForm MixedTate.Modular
open scoped MatrixGroups

namespace Classicality
open EisensteinSeries CongruenceSubgroup

namespace Rigidity
open Filter

/-- Two weight-two coordinates. -/
inductive Axis | anomaly | target

def Axis.exp : Axis → Word → ℕ
  | .anomaly => Word.r
  | .target => Word.u

def Axis.drop : Axis → Word → Word
  | .anomaly, w => { w with r := w.r - 1 }
  | .target, w => { w with u := w.u - 1 }

lemma Axis.wt {a : Axis} {w} (h : 0 < a.exp w) : (a.drop w).wt 0 + 2 = w.wt 0 := by
  cases a <;> simp [drop, exp, Word.wt] at * <;> omega

lemma Axis.inj (a : Axis) : Set.InjOn a.drop {w | 0 < a.exp w} := by
  rintro ⟨⟩ h ⟨⟩ g he
  cases a <;> simp [exp, drop] at * <;> omega

namespace Relation

variable {f : Series} {k : ℕ} (P : Relation f k)

def Minimal (_P : Relation f k) : Prop := ∀ j < k, ¬Nonempty (Relation f j)

def Has (a : Axis) : Prop := ∃ i, 0 < a.exp (P.w i)

theorem has_target : P.Has .target := by
  unfold Has Axis.exp
  by_contra! h
  obtain ⟨C,hC⟩ := background_free
  obtain ⟨i⟩ := P.inhabited
  apply Int.cast_ne_zero (α := ℂ) |>.mpr (P.nz i)
  refine hC P.w P.inj (fun j => Nat.eq_zero_of_le_zero (h j)) k
    (fun j => (P.wt j).le) f (fun j => P.c j) ?_ i
  intro n _
  simp [Algebra.smul_def, P.van]

variable {R T : Type*} [CommRing R] [CommRing T]

def eval (z a d t : R) : R :=
  ∑ i, P.c i * (P.w i).eval z a d t

def par (b : Axis) (z a d t : R) : R :=
  ∑ i, (↑(P.c i * b.exp (P.w i)) : R) * (b.drop (P.w i)).eval z a d t

theorem map_eval {G : Type*} [FunLike G R T] [RingHomClass G R T]
    (g : G) (z a d t : R) :
    g (P.eval z a d t) = P.eval (g z) (g a) (g d) (g t) := by simp [eval, Word.map_eval]

theorem map_par {G : Type*} [FunLike G R T] [RingHomClass G R T]
    (g : G) (b : Axis) (z a d t : R) :
    g (P.par b z a d t) = P.par b (g z) (g a) (g d) (g t) := by simp [par, Word.map_eval]

theorem differential [Algebra R T] (D : Derivation R T T)
    (z a d t : T) (ha : D a = 0) (hd : D d = 0) :
    D (P.eval z a d t) =
      P.par .anomaly z a d t * D z + P.par .target z a d t * D t := by
  simp only [eval, par, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_intCast,
    Word.eval, ha, hd, nsmul_eq_mul, smul_eq_mul, Axis.exp, Axis.drop]
  push_cast
  ring

def gradient (b : Axis) : Series := P.par b qe qa qd f

theorem gradient_integral (hf : f ∈ integral) (b : Axis) :
    P.gradient b ∈ integral :=
  sum_mem fun _ _ => mul_mem (intCast_mem _ _) (val_integral hf _)

theorem gradient_ne (hmin : P.Minimal) {b : Axis} (hb : P.Has b) :
    P.gradient b ≠ 0 := by
  let c (i) := P.c i * (b.exp (P.w i) : ℤ)
  have ne (i) : c i ≠ 0 ↔ 0 < b.exp (P.w i) := by simp [c, P.nz, Nat.pos_iff_ne_zero]
  have wt (i) (h) : (b.drop (P.w i)).wt 0 + 2 = k := (Axis.wt h).trans (P.wt i)
  obtain ⟨i,hi⟩ := hb
  have := wt i hi
  intro van
  refine hmin (k-2) (by omega) (relation_of_support (fun i => b.drop (P.w i)) c
    ⟨i, (ne i).mpr hi⟩ ?_ ?_ van)
  · exact fun i hi j hj e => P.inj (b.inj ((ne i).mp hi) ((ne j).mp hj) e)
  · intro j hj
    exact Nat.eq_sub_of_add_eq (wt j ((ne j).mp hj))

theorem scale (x z a d t : ℂ) :
    P.eval (x^2*z) (x^4*a) (x^12*d) (x^2*t) = x^k * P.eval z a d t := by
  rw [eval, eval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm (x^k)]
  congr 1
  simpa [P.wt] using (P.w i).scale_eval x 0 z a d t

theorem no_anomaly (h : ¬P.Has .anomaly) (z z' a d t : R) :
    P.eval z a d t = P.eval z' a d t := by
  unfold Has Axis.exp at h
  push Not at h
  simp [eval, Word.eval, fun i => Nat.eq_zero_of_le_zero (h i)]

end Relation

end Rigidity
end Classicality
end OAI.NumberTheory.Transcendence.Modularity
