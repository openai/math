module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FarmTransfer
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker

/-! # Ordnance bunker -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG _root_.CategoryTheory Space
variable {R : Roster} {S : Shape R}

namespace Model.Map

variable {O P Q : Layer S} {T U V : Trait S}
  {M : Model O T} {N : Model P U} {Z : Model Q V}

set_option backward.isDefEq.respectTransparency.types false in
def farmMap (a : M.Map N) (h : M.act.Equivariant N.act a.map) :
    M.farm.Map N.farm where
  layer := a.layer
  map := a.map
  t x := by
    change P.t.app ((a.map ≫ N.map).app x) = _
    rw [a.over, comp_app, a.layer.t]; rfl
  gdMap := h.map
  special := a.special
  comm := a.comm
  comm_arr := by
    change (a.special.equivariant.map.trans N.equivariant_spIncl.map).arr =
      (M.equivariant_spIncl.map.trans h.map).arr
    rw [← Reframe.Equivariant.gd_trans, ← Reframe.Equivariant.gd_trans]
    exact Reframe.Equivariant.gd_congr _ _ a.comm

lemma farmMap_refl :
    (refl M).farmMap M.act.equivariant_id = .refl _ := by
  unfold farmMap Farm.Map.refl
  congr 1
  exact Reframe.Equivariant.gd_refl _


lemma farmMap_trans (a : M.Map N) (b : N.Map Z) (h : M.act.Equivariant N.act a.map)
    (h' : N.act.Equivariant Z.act b.map) :
    (a.trans b).farmMap (h.trans h') = (a.farmMap h).trans (b.farmMap h') := by
  unfold farmMap Farm.Map.trans
  congr 1
  exact h.gd_trans h'

end Model.Map

namespace Ordnance

variable {A : Ordnance S} {X Y Z : A.Rig}

namespace Rig.Arrow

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

end Rig.Arrow


def bunker (A : Ordnance S) : Bunker S where
  I := A.Rig
  O := Rig.O
  M := Rig.farm
  depth _ := A.depth
  dim := S.dim
  moves _ _ := Set.range Rig.Arrow.transplant

lemma Rig.Arrow.move (a : X.Arrow Y) : a.transplant ∈ A.bunker.moves X Y := ⟨_,rfl⟩

@[simp] lemma bunker_below : A.bunker.Below X Y ↔ X ≤ Y :=
  ⟨fun ⟨_,a,_⟩ => a.le, fun ⟨a⟩ => Bunker.below a.move⟩

lemma bunker_up (X : A.Rig) : A.bunker.Up (fun Y => X ≤ Y) :=
  fun _ _ b a => a.trans (bunker_below.mp b)

end Ordnance
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
