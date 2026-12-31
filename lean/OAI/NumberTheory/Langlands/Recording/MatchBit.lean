module

public import OAI.NumberTheory.Langlands.Recording.MatchCost
public import OAI.NumberTheory.Langlands.Recording.Wire
import OAI.NumberTheory.Langlands.Recording.MatchUpper
import OAI.NumberTheory.Langlands.Recording.CylinderRack
import OAI.NumberTheory.Langlands.Recording.CylinderWire
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.AcReassociation

/-! # Paying for right-local shears with bit wiring -/

noncomputable section
namespace OAI.NumberTheory.Langlands.Recording.matchMotion

open CategoryTheory.Langlands

open scoped Ac
open Equiv Room

attribute [local instance_reducible] Room.twice Room.copies Room.slot

variable {C : Ac.{0}} [Tensor C] {S I : Type} (A : Room I C)

public lemma shear_add (f g : A.End) (i j) :
    A.shear f i j ≫ₐ A.shear g i j = A.shear (fun i j => f i j + g i j) i j := by
  simp only [Room.shear, Room.twice, Room.pair, Mor.seq_add, Mor.add_seq, Mor.seq_assoc, Mor.seq_aid, Mor.aid_seq]
  rw [raₐ% tMap_seq_tMap, bip.inl_snd]
  simp [add_assoc]

public lemma shear_zero_at (f : A.End) (i j) (h : f i j = 0) :
    A.shear f i j = aid _ := by simp [Room.shear, Room.twice, Room.pair, h]

public lemma shear_auto (f : A.End) : A.twice.Auto (A.shear f) := by
  intro i j
  refine ⟨A.shear (fun i j => -f i j) i j, ?_, ?_⟩ <;>
    rw [shear_add, shear_zero_at] <;> simp

@[instance_reducible] def two (i : I) : BiproData (fun _ : Bool => A.left i) where
  obj := bip (A.left i) (A.left i)
  incl k := if k then bip.inr else bip.inl
  proj k := if k then bip.snd else bip.fst
  diag k := by cases k <;> simp
  off {k l} h := by cases k <;> cases l <;> simp_all
  ext_out h := bip.ext_out (h false) (h true)

variable (f : ∀ j, Mor (A.right j) (A.right j))

def panel (j : I) (l k : Bool) : Mor (A.right j) (A.right j) :=
  if l = k then aid _ else if k then f j else 0

lemma panel_val (i j : I) (l k : Bool) :
    (two A i).incl k ▷ₐ A.right j ≫ₐ A.shear (A.ofRight f) i j ≫ₐ
      (two A i).proj l ▷ₐ A.right j = A.left i ◁ₐ panel A f j l k := by
  simp only [two, Room.shear, Room.twice, Room.pair, ofRight, Mor.add_seq, Mor.seq_add,
    Mor.aid_seq, Mor.seq_assoc, panel]
  simp only [tMap_seq_tMap, Mor.aid_seq, Mor.seq_aid]
  cases l <;> cases k <;> simp

variable [Finite S] [Finite I] (X : S → C) (p : S → Perm I)

def board (l k : I → Bool) : Mor A.slot A.slot :=
  tAll A.left ◁ₐ tAllMap (fun j => panel A f j (l j) (k j))

lemma board_entry (l k : I → Bool) :
    bipro.entry
      (racked (bipro X) (wordCopies (two A))
        (iso X p (shear_auto A (A.ofRight f)))).hom l k =
    bySector X (fun s => board A f (bit (p s) l) (bit (p s) k)) := by
  let h : (A.copies (two A)).End := A.shear (A.ofRight f)
  erw [racked_entry, iso_hom, word_entry _ _ _ h, matched]
  congr 1
  funext s
  let a := fun j => panel A f j (bit (p s) l j) (bit (p s) k j)
  suffices _ = slotMap (A:=A) (B:=A) (p s) (fun i => A.left i ◁ₐ a (p s i)) from
    this.trans (by rw [slotMap_local _ _ a, tAllMap_aid]; rfl)
  congr 1
  funext i
  simp only [a, bit_apply_apply, Equiv.symm_apply_apply]
  exact panel_val ..

variable [Abel C] [Measured C] [TensorMeasured C] [LengthComplete C] {X}

public lemma shear_right (F : Score (Sb (bipro X))) (hf : F.L2) (ha : A.Pos) :
    (matchMotion p F).shear A (A.ofRight f) ≤ 2 * bitCost F p := by
  erw [Motion.shear, cost_eq _ _ (shear_auto A (A.ofRight f)),
    racked_cost (wordCopies (two A)) F]
  exact cylinder_wire_cost X A.slot _ (board A f) F _ (board_entry A f X p)
    (pos_slot ha) hf

end OAI.NumberTheory.Langlands.Recording.matchMotion
