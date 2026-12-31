module

public import OAI.NumberTheory.Langlands.UFrame.Ops

/-!
# Order on germs
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.UFrame

variable {I : Type*} (U : UFrame I) (X : I → Type*)

instance germPreorder [∀ i, Preorder (X i)] : Preorder (U.Germ X) := fast_instance%
  { (inferInstance : LE (U.Germ X)), (inferInstance : LT (U.Germ X)) with
    le_refl _ := by ultra with i; exact Preorder.le_refl _
    le_trans _ _ _ := by ultra with i; exact Preorder.le_trans _ _ _
    lt_iff_le_not_ge _ _ := by ultra with i; exact Preorder.lt_iff_le_not_ge _ _ }

instance germPartialOrder [∀ i, PartialOrder (X i)] : PartialOrder (U.Germ X) := fast_instance%
  { germPreorder U X with
    le_antisymm _ _ := by ultra with i; exact PartialOrder.le_antisymm _ _ }

instance germSemilatticeSup [∀ i, SemilatticeSup (X i)] :
    SemilatticeSup (U.Germ X) := fast_instance%
  { germPartialOrder U X with
    sup := (· ⊔ ·)
    le_sup_left _ _ := by ultra with i; exact SemilatticeSup.le_sup_left _ _
    le_sup_right _ _ := by ultra with i; exact SemilatticeSup.le_sup_right _ _
    sup_le _ _ _ := by ultra with i; exact SemilatticeSup.sup_le _ _ _ }

instance germSemilatticeInf [∀ i, SemilatticeInf (X i)] :
    SemilatticeInf (U.Germ X) := fast_instance%
  { germPartialOrder U X with
    inf := (· ⊓ ·)
    inf_le_left _ _ := by ultra with i; exact SemilatticeInf.inf_le_left _ _
    inf_le_right _ _ := by ultra with i; exact SemilatticeInf.inf_le_right _ _
    le_inf _ _ _ := by ultra with i; exact SemilatticeInf.le_inf _ _ _ }

instance germLattice [∀ i, Lattice (X i)] : Lattice (U.Germ X) := fast_instance%
  { germSemilatticeSup U X, germSemilatticeInf U X with }

instance germDistribLattice [∀ i, DistribLattice (X i)] :
    DistribLattice (U.Germ X) := fast_instance%
  { germLattice U X with
    le_sup_inf _ _ _ := by ultra with i; exact DistribLattice.le_sup_inf _ _ _ }


variable {X}

instance [∀ i, LE (X i)] [∀ i, OrderBot (X i)] : OrderBot (U.Germ X) where
  toBot := inferInstance
  bot_le _ := by ultra with i; exact bot_le

instance [∀ i, LE (X i)] [∀ i, OrderTop (X i)] : OrderTop (U.Germ X) where
  toTop := inferInstance
  le_top _ := by ultra with i; exact le_top

instance [∀ i, LE (X i)] [∀ i, BoundedOrder (X i)] : BoundedOrder (U.Germ X) where
  toOrderTop := inferInstance
  toOrderBot := inferInstance

noncomputable instance [∀ i, LinearOrder (X i)] : LinearOrder (U.Germ X) where
  toPartialOrder := inferInstance
  toMin := inferInstance
  toMax := inferInstance
  le_total _ _ := by ultra with i; exact le_total _ _
  toDecidableLE := Classical.decRel _
  min_def a b := by
    split <;> rename_i h
    · ultra [h] with i hi; exact min_eq_left hi
    · ultra [h] with i hi; exact min_eq_right (le_of_not_ge hi)
  max_def a b := by
    split <;> rename_i h
    · ultra [h] with i hi; exact max_eq_right hi
    · ultra [h] with i hi; exact max_eq_left (le_of_not_ge hi)

instance [∀ i, LT (X i)] [∀ i, DenselyOrdered (X i)] : DenselyOrdered (U.Germ X) where
  dense x _ := by
    have : ∀ i, Nonempty (X i) := fun i => ⟨x.rep i⟩
    ultra with i
    exact DenselyOrdered.dense _ _


instance [∀ i, LT (X i)] [∀ i, NoMaxOrder (X i)] : NoMaxOrder (U.Germ X) where
  exists_gt x := by
    have : ∀ i, Nonempty (X i) := fun i => ⟨x.rep i⟩
    ultra with i
    exact exists_gt _

instance [∀ i, LT (X i)] [∀ i, NoMinOrder (X i)] : NoMinOrder (U.Germ X) where
  exists_lt x := by
    have : ∀ i, Nonempty (X i) := fun i => ⟨x.rep i⟩
    ultra with i
    exact exists_lt _

end OAI.NumberTheory.Langlands.UFrame
