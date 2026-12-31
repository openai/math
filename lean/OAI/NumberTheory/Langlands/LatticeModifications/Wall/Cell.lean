module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RigBunker

/-!
# Working over an unactivated layer

A cell is like a rig, but over a layer with no reading. This is
convenient when using support on branches. Keep enough arrow
information to work with arbitrary activity later.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG _root_.CategoryTheory

variable {R : Roster} {S : Shape R}

namespace Layer.Map

variable {O P : Layer S}

@[simp] lemma refl_trans (a : O.Map P) : (refl O).trans a = a :=
  ext (one_mul _) (Category.id_comp _)

@[simp] lemma trans_refl (a : O.Map P) : a.trans (.refl P) = a :=
  ext (mul_one _) (Category.comp_id _)

end Layer.Map

namespace Ordnance

structure Cell (A : Ordnance S) (O : Layer S) where
  M : Model O A.T
  nice : M.Nice
  loose : M.Loose A.N
  high : A.floor ≤ O.level

variable {A : Ordnance S} {O P Q : Layer S}

abbrev Rig.cell (X : A.Rig) : A.Cell X.O := ⟨X.M,X.nice,X.loose,X.high⟩

namespace Cell

abbrev rig (X : A.Cell O) (r : Reading A.D O) : A.Rig :=
  ⟨O,r,X.M,X.nice,X.loose,X.high⟩

abbrev farm (X : A.Cell O) : Farm O := X.M.farm

/-- The map of layers is a field of an arrow, not an index. -/
structure Arrow (X : A.Cell O) (Y : A.Cell P) where
  map : Y.M.Map X.M
  unit : map.layer.e = 1
  equivariant : Y.M.act.Equivariant X.M.act map.map


namespace Arrow

variable {X : A.Cell O} {Y : A.Cell P} {Z : A.Cell Q}

abbrev layer (a : X.Arrow Y) : P.Map O := a.map.layer
abbrev special (a : X.Arrow Y) := a.map.special

def refl (X : A.Cell O) : X.Arrow X where
  map := .refl _
  unit := rfl
  equivariant := X.M.act.equivariant_id

def trans (a : X.Arrow Y) (b : Y.Arrow Z) : X.Arrow Z where
  map := b.map.trans a.map
  unit := by change b.map.layer.e * a.map.layer.e = 1; rw [a.unit,b.unit,mul_one]
  equivariant := b.equivariant.trans a.equivariant

@[simp] lemma layer_refl : (refl X).layer = .refl _ := rfl
@[simp] lemma layer_trans (a : X.Arrow Y) (b : Y.Arrow Z) :
    (a.trans b).layer = b.layer.trans a.layer := rfl

def rig (a : X.Arrow Y) (r s) (h : a.layer.Reads s r) : (X.rig r).Arrow (Y.rig s) :=
  ⟨a.map,a.unit,h,a.equivariant⟩

def farmMap (a : X.Arrow Y) : Y.farm.Map X.farm := a.map.farmMap a.equivariant
def transplant (a : X.Arrow Y) : X.farm.Transplant Y.farm := a.farmMap.transplant

lemma scalar (a : X.Arrow Y) : a.transplant.fee (VDivR.scalar _) = VDivR.scalar _ := by
  rw [transplant,Farm.Map.fee_scalar,show a.farmMap.layer.e = 1 from a.unit]
  exact one_smul ℕ _

lemma farmMap_refl : (refl X).farmMap = .refl _ := Model.Map.farmMap_refl
lemma farmMap_trans (a : X.Arrow Y) (b : Y.Arrow Z) :
    (a.trans b).farmMap = b.farmMap.trans a.farmMap :=
  Model.Map.farmMap_trans _ _ _ _

@[simp] lemma transplant_refl : (refl X).transplant = .id _ := by
  rw [transplant,farmMap_refl,Farm.Map.transplant_refl]

@[simp] lemma transplant_trans (a : X.Arrow Y) (b : Y.Arrow Z) :
    (a.trans b).transplant = b.transplant.comp a.transplant := by
  rw [transplant,farmMap_trans,Farm.Map.transplant_trans]; rfl

end Arrow


instance : Preorder (A.Cell O) where
  le X Y := ∃ a : X.Arrow Y, a.layer = .refl _
  le_refl X := ⟨.refl X,rfl⟩
  le_trans _ _ _ := by
    rintro ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a.trans b,by simp [ha,hb]⟩

lemma le_iff {X Y : A.Cell O} : X ≤ Y ↔ ∃ a : X.Arrow Y, a.layer = .refl _ := Iff.rfl

end Cell

def Rig.Arrow.cell {X Y : A.Rig} (a : X.Arrow Y) : X.cell.Arrow Y.cell :=
  ⟨a.map,a.unit,a.equivariant⟩

def cellar (A : Ordnance S) (O : Layer S) : Bunker S where
  I := A.Cell O
  O _ := O
  M := Cell.farm
  depth _ := A.depth
  dim := S.dim
  moves _ _ := Cell.Arrow.transplant '' {a | a.layer = .refl _}

variable {X Y : A.Cell O}

lemma Cell.Arrow.move (a : X.Arrow Y) (h : a.layer = .refl _) :
    a.transplant ∈ (A.cellar O).moves X Y := ⟨a,h,rfl⟩

lemma cellar_below : (A.cellar O).Below X Y ↔ X ≤ Y :=
  ⟨fun ⟨_,a,h,_⟩ => ⟨a,h⟩, fun ⟨_,h⟩ => ⟨_,_,h,rfl⟩⟩

end Ordnance
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
