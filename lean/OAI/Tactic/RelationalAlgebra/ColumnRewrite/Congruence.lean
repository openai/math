module
public import OAI.Tactic.SIMD.Col.Rank

/-!
Equivalence and congruence lemmas for column program optimization.
-/

public section
namespace OAI.Tactic.RelationalAlgebra.ColumnRewrite
open OAI.Tactic.SIMD

/-- Like `Col.Agree`, with the two widths permitted to be spelled differently. -/
structure Same (n : Nat) {w k : Nat} (x : Col w) (y : Col k) : Prop where
  val : ∀ i, i < n → (x i).toNat = (y i).toNat

theorem Same.eq {n w} {x y : Col w} (h : Same n x y) : Col.Agree n x y :=
  fun i hi => BitVec.toNat_inj.mp (h.val i hi)

theorem same {n w} {x y : Col w} (h : Col.Agree n x y) : Same n x y :=
  ⟨fun i hi => BitVec.toNat_inj.mpr (h i hi)⟩

theorem refl (n w) (x : Col w) : Same n x x := same fun _ _ => rfl

theorem symm (n w) (x y : Col w) (h : Same n x y) : Same n y x :=
  same fun i hi => (h.eq i hi).symm

theorem trans (n w) (x y z : Col w) (h : Same n x y) (g : Same n y z) : Same n x z :=
  same fun i hi => (h.eq i hi).trans (g.eq i hi)

theorem transferAll (n) (x y : Col 1) (h : Same n x y) (hy : Col.All n y) : Col.All n x :=
  fun i hi => (h.eq i hi).trans (hy i hi)

theorem transferSorted (n w) (x y : Col w) (h : Same n x y) (hy : Col.Sorted n y) :
    Col.Sorted n x :=
  fun i hi => by rw [h.eq (i+1) hi, h.eq i (by omega)]; exact hy i hi

theorem allOne (n) : Col.All n (Col.lit 1 1) := fun _ _ => rfl

theorem sortedLit (n w x) : Col.Sorted n (Col.lit w x) := fun _ _ => BitVec.le_refl _

theorem allEmpty (x : Col 1) : Col.All 0 x := fun _ h => by omega

theorem wZero (n) (x : Col 0) : Same n x (Col.lit 0 0) :=
  same fun _ _ => Subsingleton.elim ..

theorem nEmpty (w) (x : Col w) : Same 0 x (Col.lit w 0) :=
  same fun _ h => by omega

/-! Congruence for scalar primitives. -/
theorem congExtract (n w s k) (x y : Col w) (h : Same n x y) :
    Same n (Col.extract w s k x) (Col.extract w s k y) :=
  same fun i hi => by rw [Col.extract, Col.extract, h.eq i hi]

theorem congNot (n w) (x y : Col w) (h : Same n x y) :
    Same n (Col.not w x) (Col.not w y) :=
  same fun i hi => by rw [Col.not, Col.not, h.eq i hi]

theorem congMux (n w) (c : Col 1) (x y : Col w) (c' : Col 1) (x' y' : Col w)
    (g : Same n c c') (h : Same n x x') (h' : Same n y y') :
    Same n (Col.mux w c x y) (Col.mux w c' x' y') :=
  same fun i hi => by rw [Col.mux, Col.mux, g.eq i hi, h.eq i hi, h'.eq i hi]

section
variable (n w : Nat) (x : Col w) (y : Col w) (x' : Col w) (y' : Col w)
variable (h : Same n x x') (g : Same n y y')
include h g

theorem congAnd : Same n (Col.and w x y) (Col.and w x' y') :=
  same fun i hi => by unfold Col.and; rw [h.eq i hi, g.eq i hi]

theorem congOr : Same n (Col.or w x y) (Col.or w x' y') :=
  same fun i hi => by unfold Col.or; rw [h.eq i hi, g.eq i hi]

theorem congXor : Same n (Col.xor w x y) (Col.xor w x' y') :=
  same fun i hi => by unfold Col.xor; rw [h.eq i hi, g.eq i hi]

theorem congEq : Same n (Col.eq w x y) (Col.eq w x' y') :=
  same fun i hi => by unfold Col.eq; rw [h.eq i hi, g.eq i hi]

theorem congUlt : Same n (Col.ult w x y) (Col.ult w x' y') :=
  same fun i hi => by unfold Col.ult; rw [h.eq i hi, g.eq i hi]

theorem congAdd : Same n (Col.add w x y) (Col.add w x' y') :=
  same fun i hi => by unfold Col.add; rw [h.eq i hi, g.eq i hi]

theorem congSub : Same n (Col.sub w x y) (Col.sub w x' y') :=
  same fun i hi => by unfold Col.sub; rw [h.eq i hi, g.eq i hi]

theorem congMul : Same n (Col.mul w x y) (Col.mul w x' y') :=
  same fun i hi => by unfold Col.mul; rw [h.eq i hi, g.eq i hi]

theorem congUdiv : Same n (Col.udiv w x y) (Col.udiv w x' y') :=
  same fun i hi => by unfold Col.udiv; rw [h.eq i hi, g.eq i hi]

theorem congUmod : Same n (Col.umod w x y) (Col.umod w x' y') :=
  same fun i hi => by unfold Col.umod; rw [h.eq i hi, g.eq i hi]

end

section
variable (n w k : Nat) (x : Col w) (y : Col k) (x' : Col w) (y' : Col k)
variable (h : Same n x x') (g : Same n y y')
include h g

theorem congApp : Same n (Col.app w k x y) (Col.app w k x' y') :=
  same fun i hi => by unfold Col.app; rw [h.eq i hi, g.eq i hi]

theorem congShl : Same n (Col.shl w k x y) (Col.shl w k x' y') :=
  same fun i hi => by unfold Col.shl; rw [h.eq i hi, g.eq i hi]

theorem congLshr : Same n (Col.lshr w k x y) (Col.lshr w k x' y') :=
  same fun i hi => by unfold Col.lshr; rw [h.eq i hi, g.eq i hi]

end

/-! Congruence for column operations. -/
theorem congCat (n w m) (x y x' y' : Col w) (h : Same m x x') (g : Same (n-m) y y') :
    Same n (Col.cat m x y) (Col.cat m x' y') :=
  same fun i hi => by
    rw [Col.cat, Col.cat]
    split
    · exact h.eq i ‹_›
    · exact g.eq _ (by omega)

theorem congDrop (n w s m : Nat) (x y : Col w) (h : Same m x y) (ok : Nat.ble (s+n) m = true) :
    Same n (Col.drop s x) (Col.drop s y) :=
  same fun i hi => h.eq (s+i) (by simp at ok; omega)

theorem congLookup (n w k m) (x : Col w) (y : Col k) (x' : Col w) (y' : Col k)
    (h : Same m x x') (g : Same n y y') :
    Same n (Col.lookup w k m x y) (Col.lookup w k m x' y') :=
  same fun i hi => by
    unfold Col.lookup Col.get
    rw [g.eq i hi]
    split
    · exact h.eq _ ‹_›
    · rfl

private theorem congrCount {m w} {x y : Col w} (h : Col.Agree m x y) (q : BitVec w) :
    Col.countLT x q m = Col.countLT y q m := by
  induction m with
  | zero => simp [Col.countLT]
  | succ m ih =>
    rw [Col.countLT, Col.countLT, h m (by omega), ih (fun i _ => h i (by omega))]

theorem rankCount {m w k} (x : Col w) (q : BitVec w) :
    Col.rank k m x q = BitVec.ofNat k (Col.countLT x q m) := by
  rw [Col.rank, (Col.countLocked m x q).property]

theorem congRank (n w k m) (x y x' y' : Col w) (h : Same m x x') (g : Same n y y') :
    Same n (Col.rankCol w k m x y) (Col.rankCol w k m x' y') :=
  same fun i hi => by
    unfold Col.rankCol
    rw [g.eq i hi, rankCount, rankCount, congrCount h.eq]

end OAI.Tactic.RelationalAlgebra.ColumnRewrite
