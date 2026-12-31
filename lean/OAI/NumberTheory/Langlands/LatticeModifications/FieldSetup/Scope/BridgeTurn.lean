module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.BridgeFrame

/-! Frobenius descent of combination. -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open ArithmeticGeometry.Langlands

open Matrix MGL _root_.OAI.NumberTheory.Langlands.Witt Rep
open scoped Laurent.PAdic

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} (l : S.Scope p)
open Coil

private lemma Bf_one (i j) :
    turn p 1 (l.Bf.val i j) = l.Bf.val (S.colorPerm l.theta i) j := by
  rw [Bf_tube, turn_one]
  let f := CpUnram.toFrame p
  change Frame.frob (f (l.sender (S.B.val i j))) =
    f (l.sender (S.B.val (S.colorPerm l.theta i) j))
  unfold f
  rw [← CpUnram.toFrame_frob, frob_sender, B_colorPerm]

private lemma Bf_all (k : ℤ) (i j) :
    turn p k (l.Bf.val i j) = l.Bf.val (S.colorPerm (l.theta ^ k) i) j := by
  have step (k : ℤ) :
      turn p (k+1) (l.Bf.val i j) = l.Bf.val (S.colorPerm (l.theta ^ (k+1)) i) j ↔
      turn p k (l.Bf.val i j) = l.Bf.val (S.colorPerm (l.theta ^ k) i) j := by
    rw [add_comm k, turn_add, zpow_add, zpow_one, map_mul, Equiv.Perm.mul_apply, ← Bf_one]
    exact (turn p 1).injective.eq_iff
  induction k using Int.induction_on with
  | zero => rw [turn_zero, zpow_zero, map_one]; rfl
  | succ k ih => exact (step _).mpr ih
  | pred k ih =>
    rw [← step, sub_add_cancel]
    exact ih

private lemma Bf_twist (k) (i j) :
    (twist p k l.Bf).val i j = l.Bf.val (S.colorPerm (l.theta ^ k) i) j :=
  Bf_all ..

private lemma idx (k : ℤ) (i) :
    S.idxEmb (S.rowPerm (l.theta ^ k) i) = (l.perm ^ k) (S.idxEmb i) := by
  rw [S.idxEmb_rowPerm, map_zpow]
  rfl

lemma Bf_fixed {k : ℤ} (h : l.perm ^ k = 1) : twist p k l.Bf = l.Bf := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  have e : S.rowPerm (l.theta ^ k) i.2.2 = i.2.2 :=
    S.idxEmb.injective (by rw [idx,h]; rfl)
  rw [Bf_twist, colorPerm_apply, e]

private def fresh (k : ℤ) (x : S.Rows (FrameC p)) : S.Rows (FrameC p) :=
  fun i => twist p k (x ((l.perm ^ k).symm i))

private lemma fresh_split (k) (x y) (i j) :
    (twist p k (S.splitW (x,y))).val i j =
    (S.splitW (fresh l k x, fresh l k y)).val
      (S.colorPerm (l.theta ^ k) i) (S.colorPerm (l.theta ^ k) j) := by
  have e (a : Part) (σ) :
      S.select a (fresh l k x, fresh l k y) ((l.perm ^ k) σ) =
      S.select a ((fun i => twist p k (x i)), (fun i => twist p k (y i))) σ := by
    cases a <;> simp [select,fresh]
  rw [twist, map_splitW, splitW_apply, splitW_apply, colorPerm_apply, colorPerm_apply]
  simp only [EmbeddingLike.apply_eq_iff_eq, idx, e]
  rfl

private lemma link (x) : l.Bf * l.combine x = S.splitW x * l.Bf := by
  simp [combine,mul_assoc]

lemma fresh_combine (k x y) :
    twist p k (l.combine (x, y)) = l.combine
      ((fun i => twist p k (x ((l.perm ^ k).symm i))),
       (fun i => twist p k (y ((l.perm ^ k).symm i)))) := by
  apply mul_left_cancel (a := l.Bf)
  rw [link]
  refine Units.ext (Matrix.ext fun i j => ?_)
  let e := S.colorPerm (l.theta ^ k)
  obtain ⟨i,rfl⟩ := e.surjective i
  have h := congrArg (twist p k) (link l (x,y))
  rw [map_mul,map_mul] at h
  have h' := congrArg (fun g : Fr p S.Main => g.val i j) h
  simp only [Units.val_mul, Matrix.mul_apply, Bf_twist, fresh_split l] at h' ⊢
  refine h'.trans (Fintype.sum_equiv e _ _ (fun _ => rfl))

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
