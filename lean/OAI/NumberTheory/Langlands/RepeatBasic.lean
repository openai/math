module

public import OAI.NumberTheory.Langlands.RepeatCoherence
import OAI.NumberTheory.Langlands.LMS.Basic

/-! Basic metric and gate identities of repetition. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS

variable {C : Ac} [Tensor C] [Rows C] {tight : Bool} (S : LMS C tight)
  {A : Row C} (I : Type*) [Finite I] [Nonempty I]

@[simp] theorem rep_zero : S.rep I (A := A) 0 = 0 := by simp [rep]

@[simp] theorem dist_rep (x y : S A) :
    dist (S.rep I x) (S.rep I y) = dist x y := by simp [rep]

theorem isometry_rep : Isometry (S.rep I (A := A)) :=
  Isometry.of_dist_eq (S.dist_rep I)

theorem rep_shift (x : S A) (t : ℝ) : S.rep I (shift x t) = shift (S.rep I x) t := by
  simp only [rep, mul_shift, act_shift]

@[simp] theorem rep_le_rep {x y : S A} : S.rep I x ≤ S.rep I y ↔ x ≤ y := by simp [rep]

theorem scalarBound_rep_iff {x : S A} :
    IsScalarBound 0 (S.rep I x) ↔ IsScalarBound 0 x := by
  unfold IsScalarBound
  congr! 1
  rw [← S.rep_zero (A := A) I]
  simp only [← rep_shift, rep_le_rep]

variable {J K : Type*} [Finite J] [Nonempty J] [Finite K] [Nonempty K]

@[simp] theorem tile_zero : S.tile I (0 : S (A.reps J)) = 0 := by simp [tile]

@[simp] theorem dist_tile (x y : S (A.reps J)) :
    dist (S.tile I x) (S.tile I y) = dist x y := by simp [tile]

theorem isometry_tile : Isometry (S.tile I (A := A) (J := J)) :=
  Isometry.of_dist_eq (S.dist_tile I)

@[simp] theorem gap_tile (x y : S (A.reps J)) :
    gap (S.tile I x) (S.tile I y) = gap x y := by simp [tile, rep]

@[simp] theorem tile_le_tile {x y : S (A.reps J)} :
    S.tile I x ≤ S.tile I y ↔ x ≤ y := by simp [tile]

theorem tile_shift (x : S (A.reps J)) (t : ℝ) :
    S.tile I (shift x t) = shift (S.tile I x) t := by simp only [tile, rep_shift, act_shift]

theorem tile_sup (x y : S (A.reps J)) : S.tile I (x ⊔ y) = S.tile I x ⊔ S.tile I y := by
  simp only [tile, rep, mul_sup_right, act_sup]

theorem tile_inf (x y : S (A.reps J)) : S.tile I (x ⊓ y) = S.tile I x ⊓ S.tile I y := by
  simp only [tile, rep, mul_inf_right, act_inf]

variable {I} [QLinear C] (g : MatIso I J)

@[simp] theorem gate_refl (x : S (A.reps I)) : S.gate (.refl I) x = x := by
  rw [gate, Row.gate_refl, act_refl]

theorem gate_trans (h : MatIso J K) (x : S (A.reps I)) :
    S.gate (g.trans h) x = S.gate h (S.gate g x) := by
  simp only [gate, Row.gate_trans, act_trans]

@[simp] theorem gate_zero : S.gate g (A := A) 0 = 0 := S.act_zero ..

@[simp] theorem dist_gate (x y : S (A.reps I)) :
    dist (S.gate g x) (S.gate g y) = dist x y := S.dist_act ..

@[simp] theorem gap_gate (x y : S (A.reps I)) :
    gap (S.gate g x) (S.gate g y) = gap x y := S.gap_act ..

theorem isometry_gate : Isometry (S.gate g (A := A)) := S.isometry_act _

@[simp] theorem gate_le_gate {x y : S (A.reps I)} :
    S.gate g x ≤ S.gate g y ↔ x ≤ y := S.act_le_act ..

theorem gate_shift (x : S (A.reps I)) (t : ℝ) :
    S.gate g (shift x t) = shift (S.gate g x) t := S.act_shift ..

theorem gate_sup (x y : S (A.reps I)) : S.gate g (x ⊔ y) = S.gate g x ⊔ S.gate g y :=
  S.act_sup ..

theorem gate_inf (x y : S (A.reps I)) : S.gate g (x ⊓ y) = S.gate g x ⊓ S.gate g y :=
  S.act_inf ..

@[simp] theorem gate_symm_gate (x : S (A.reps I)) : S.gate g.symm (S.gate g x) = x := by
  simp [← gate_trans]

theorem switch_twice (x : S (A.reps (I × J))) :
    S.gate (.ofEquiv (Equiv.prodComm J I)) (S.gate (.ofEquiv (Equiv.prodComm I J)) x) = x := by
  simpa [← MatIso.ofEquiv_symm] using
    S.gate_symm_gate (.ofEquiv (Equiv.prodComm I J)) x

theorem gate_switched_tile (f : MatIso I I) (x : S (A.reps I)) :
    S.gate ((MatIso.refl I).kronecker f)
      (S.gate (.ofEquiv (Equiv.prodComm I I)) (S.tile I x)) =
      S.gate (.ofEquiv (Equiv.prodComm I I)) (S.tile I x) := by
  have eq : (MatIso.ofEquiv (Equiv.prodComm I I)).trans ((MatIso.refl I).kronecker f) =
      (f.kronecker (.refl I)).trans (.ofEquiv (Equiv.prodComm I I)) := by
    apply MatIso.ext
    ext
    simp [MatIso.mat_ofEquiv_trans, MatIso.mat_trans_ofEquiv, mul_comm]
  rw [← gate_trans, eq, gate_trans, gate_tile, gate_refl]

theorem dist_gate_le (f : MatIso I I) (x : S (A.reps I)) :
    dist x (S.gate f x) ≤ 2 * S.switchMove x := by
  rw [← S.dist_tile I, ← S.gate_tile (.refl I), two_mul]
  unfold switchMove
  refine le_trans (dist_triangle _ (S.gate (.ofEquiv (Equiv.prodComm I I)) (S.tile I x)) _)
    (add_le_add le_rfl ?_)
  nth_rewrite 1 [← S.gate_switched_tile f x]
  rw [S.dist_gate, dist_comm]

theorem switchMove_le (x : S (A.reps I)) (y : S A) :
    S.switchMove x ≤ 2 * dist x (S.rep I y) := by
  rw [two_mul, ← S.dist_tile I, S.tile_rep]
  unfold switchMove
  refine le_trans (dist_triangle _ _ _) (add_le_add le_rfl ?_)
  nth_rewrite 1 [← S.gate_rep (.ofEquiv (Equiv.prodComm I I)) y]
  rw [S.dist_gate, dist_comm]

end OAI.NumberTheory.Langlands.LMS

namespace OAI.NumberTheory.Langlands

universe u

/-- Bounded points invariant under all gates are repetitions. -/
class RepDescent : Prop where
  fixed {C : Ac.{u}} [Tensor C] [Rows C] [QLinear C] {S : LMS C}
    {A : Row C} {I : Type} [Finite I] [Nonempty I] {x : S (A.reps I)} :
    IsScalarBound 0 x → (∀ g : MatIso I I, S.gate g x = x) → ∃ y : S A, S.rep I y = x

end OAI.NumberTheory.Langlands
