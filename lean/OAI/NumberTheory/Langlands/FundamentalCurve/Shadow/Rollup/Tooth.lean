module

public import OAI.CategoryTheory.Langlands.SwapRight
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Tensor mechanism for packing

Identify a target wire Z with Y ⊗ X (a "tooth"). On Z ⊗ X there is
now a switch: transpose the two X's. Conjugation therefore moves
operators on X to operators on Z, by amplification and isomorphism.
We check this also works with spectators present. The
`Fuse` relation says successive switches realize a larger switch,
our way of ensuring coherent packing of a family into Z.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rollup
open scoped Ac

variable {C : Ac} [Tensor C]

structure Tooth (Z X : C) where
  Y : C
  e : IsoA (Y ⊗ₒ X) Z

namespace Tooth

open CategoryTheory.Langlands

variable {Z X T : C} (t : Tooth Z X)

def flip : Mor (Z ⊗ₒ X) (Z ⊗ₒ X) :=
  t.e.inv ▷ₐ X ≫ₐ (tSwapRight _ _ _).hom ≫ₐ t.e.hom ▷ₐ X

theorem twice : t.flip ≫ₐ t.flip = aid _ := by
  simp only [flip, Mor.seq_assoc]
  rw [raₐ% (wr_seq ..).symm, IsoA.hom_inv, tMap_aid, Mor.aid_seq,
    raₐ% tSwapRight_invol, ← wr_seq, IsoA.inv_hom, tMap_aid]

/-- Fusion, on (Z X) T. -/
def Fuse (s : Tooth Z T) (p : Tooth Z (X ⊗ₒ T)) : Prop :=
  (tAssoc Z X T).hom ≫ₐ p.flip ≫ₐ (tAssoc _ _ _).inv =
  ((tSwapRight Z X T).hom ≫ₐ s.flip ▷ₐ X ≫ₐ (tSwapRight _ _ _).inv) ≫ₐ t.flip ▷ₐ T

variable (U : C)

def view : IsoA (t.Y ⊗ₒ X ⊗ₒ U) (Z ⊗ₒ U) :=
  (tAssoc t.Y X U).symm.trans (t.e.tensor (.refl _))

def gain : IsoA ((X ⊗ₒ U) ⊗ₒ t.Y) (Z ⊗ₒ U) :=
  (tBraid _ _).trans (t.view U)

/-- Switch with spectator, expressed after reordering. -/
def cross : Mor (Z ⊗ₒ X ⊗ₒ U) ((Z ⊗ₒ U) ⊗ₒ X) :=
  (tAssoc Z X U).inv ≫ₐ t.flip ▷ₐ U ≫ₐ (tSwapRight Z X U).hom

theorem cross_eq :
    t.cross U = t.e.inv ▷ₐ (X ⊗ₒ U) ≫ₐ
      (tSwapRight t.Y X (X ⊗ₒ U)).hom ≫ₐ (t.view U).hom ▷ₐ X := by
  apply (tAssoc Z X U).hom_isIso.cancel_left.mp
  rw [cross, raₐ% IsoA.hom_inv]
  rw [← raₐ% tAssoc_nat₁, raₐ% (tSwapRight_mul ..).symm]
  change _ = _ ≫ₐ _ ≫ₐ _ ≫ₐ _ ≫ₐ ((tAssoc _ _ _).inv ≫ₐ t.e.hom ▷ₐ U) ▷ₐ X
  rw [← wr_seq, raₐ% IsoA.hom_inv]
  simp only [flip, wr_seq, Mor.seq_assoc]
  rw [tSwapRight_nat]


variable {U} (a : Mor (X ⊗ₒ U) (X ⊗ₒ U))

def blow : Mor (Z ⊗ₒ U) (Z ⊗ₒ U) :=
  (t.gain U).inv ≫ₐ a ▷ₐ t.Y ≫ₐ (t.gain U).hom

theorem view_blow :
    (t.view U).hom ≫ₐ t.blow a = t.Y ◁ₐ a ≫ₐ (t.view U).hom := by
  rw [blow, gain, IsoA.trans_hom, IsoA.trans_inv, Mor.seq_assoc, raₐ% tBraid_nat,
    raₐ% IsoA.inv_hom, raₐ% IsoA.hom_inv]

theorem cross_blow :
    (Z ◁ₐ a) ≫ₐ t.cross U = t.cross U ≫ₐ t.blow a ▷ₐ X := by
  simp only [cross_eq, Mor.seq_assoc]
  rw [← wr_seq, view_blow, wr_seq, ← raₐ% tSwapRight_nat, tMap_aid,
    raₐ% wr_seq_wl, raₐ% wl_seq_wr]

theorem carry :
    ((tAssoc Z X U).hom ≫ₐ Z ◁ₐ a ≫ₐ (tAssoc _ _ _).inv) ≫ₐ t.flip ▷ₐ U =
    t.flip ▷ₐ U ≫ₐ
      ((tSwapRight _ _ _).hom ≫ₐ t.blow a ▷ₐ X ≫ₐ (tSwapRight _ _ _).inv) := by
  apply (tSwapRight Z X U).hom_isIso.cancel_right.mp
  apply (tAssoc Z X U).inv_isIso.cancel_left.mp
  simpa only [cross, Mor.seq_assoc, IsoA.inv_hom, raₐ% IsoA.inv_hom, Mor.seq_aid] using
    t.cross_blow a

