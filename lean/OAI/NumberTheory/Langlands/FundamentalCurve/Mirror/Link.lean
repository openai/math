module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Mantle
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Mixture
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Concoct

/-! Multiplying Mantles. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open CategoryTheory.Langlands

open ED Code Torsion
open scoped Ac Space

set_option autoImplicit false
variable {L : Type} [AddCommGroup L]
variable [Phases]

open Var
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Tensor C] [Abel C]
variable [Space N] [Space C] {S : Stage M N C}
variable {X Y : C} {s : Sheet S X} {t : Sheet S Y}


@[instance_reducible]
def Tile.solo (t : Tile L X) : Mosaic L X where
  ι := Unit
  piece _ := X
  tile _ := t
  split := (BiproData.single Unit X).toOn

variable [TensorExact C]

namespace Mantle

section
omit [Space C]

variable [PhaseLaws]

/-- Product on two sheets. -/
def Pair (a : Mantle L s) (b : Mantle L t) (c : Mantle L (s.tensor t)) :=
  ∀ i j, (a.tile i).Pair (b.tile j) (c.tile (i,j))

/-- Product with a passive tile. -/
def Pad {Z : N} (a : Mantle L s) (b : Tile L Z) (c : Mantle L (s.amp Z)) :=
  ∀ i, (a.tile i).Pair b (c.tile i)

variable {a : Mantle L s}

omit [TensorExact C] in
lemma Pair.iso {b : Mantle L t} {c}
    (h : a.Pair b c) (ha : a.Iso) (hb : b.Iso) : c.Iso := by
  rintro ⟨i,j⟩ x
  exact ((h i j).q x).trans (by rw [ha,hb,zero_add])

omit [TensorExact C] in
lemma Pad.iso {Z : N} {b : Tile L Z} {c}
    (h : a.Pad b c) (ha : a.Iso) (hb : ∀ x, b.q x = 0) : c.Iso :=
  fun i x => ((h i).q x).trans (by erw [ha,hb,zero_add])

variable [Abel N] [Measured N] [SpaceTensor N] {W : Bank N}

lemma Backed.pair {b : Mantle L t}
    (ha : a.Backed W) (hb : b.Backed W) (hw : W.Deep) :
    ∃ c, a.Pair b c ∧ c.Backed W := by
  choose tiles hp hg using fun i j => Tile.exists_pair hw (ha i) (hb j)
  exact ⟨⟨a.valid.tensor b.valid,fun i => tiles i.1 i.2⟩,
    fun i j => hp i j,fun i => hg i.1 i.2⟩

lemma Backed.pad {Z : N} {b : Tile L Z}
    (ha : a.Backed W) (hb : W.good b) (hw : W.Deep) :
    ∃ c, a.Pad b c ∧ c.Backed W := by
  choose tiles hp hg using fun i => Tile.exists_pair hw (ha i) hb
  exact ⟨⟨a.valid.amp Z,tiles⟩,hp,hg⟩

end

variable [Wired S]

def pill (S : Stage M N C) [Wired S] {Z : N} (b : Tile L Z) : Mosaic L (S.amp Z) :=
  (b.map S.amp.toAF Wired.linear).solo

omit [TensorExact C] [Tensor C] in
lemma total_zero [Measured C] (m : Mosaic L X) {x} (h : ∀ i, (m.tile i).q x = 0) :
    m.total x = 0 := by simp [Mosaic.total,h]

variable [Measured C] [PhaseLaws] [Division] [TorsionData] [UnaryLaws] [SpaceTensor C]

variable {a : Mantle L s}

lemma Pair.mixes {b : Mantle L t} {c}
    (h : a.Pair b c) (ha : a.Iso) (hb : b.Iso) :
    a.room.Mixes b.room c.room where
  total x := by
    rw [total_zero a.room (fun i => ha i x), total_zero b.room (fun i => hb i x),
      total_zero _ (fun i => h.iso ha hb i x),mul_zero,mul_zero,add_zero]
  mul x d u e v := Mosaic.concoct (fun i j f g =>
    (h i j).couple (hf:=s.linear i) (hg:=t.linear j)
      (x:=x) (d:=d) (u:=u) (e:=e) (v:=v)
      ((s.tensor t).linear (i,j)) f g
      (a.valid.exitTensor b.valid i j)
      (s.joinStripe_nat t i j) (fun m => c.room.slot (i,j) m))

lemma Pad.mixes {Z : N} {b : Tile L Z} {c}
    (h : a.Pad b c) (ha : a.Iso) (hb : ∀ x, b.q x = 0) :
    a.room.Mixes (pill S b) c.room where
  total x := by
    rw [total_zero a.room (fun i => ha i x), total_zero (pill S b) (fun _ => hb x),
      total_zero c.room (fun i => h.iso ha hb i x),mul_zero,mul_zero,add_zero]
  mul x d u e v := Mosaic.concoct (fun i _ f g =>
    (h i).couple (hf:=s.linear i) (hg:=Wired.linear (S:=S))
      (x:=x) (d:=d) (u:=u) (e:=e) (v:=v)
      ((s.amp Z).linear i) f g
      (a.valid.exitAmp Z i)
      (s.stretch_nat i) (fun m => c.room.slot i m))

end Mantle

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
