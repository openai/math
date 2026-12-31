module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Valid
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Refine
public import OAI.NumberTheory.Langlands.AG.SpaceRed
public import OAI.NumberTheory.Langlands.AG.GD.Cart
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bed

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG AG.Space _root_.CategoryTheory Shape

variable {R : Roster} {S : Shape R} {D : Setting R} {O : Layer S}
    {Y : Special O} {A B C : R.Alg}

namespace Special

/-- The reduced restriction is preserved by the reframe action. -/
def Shelters (Y : Special O) (s : Set Y.space.Pt) : Prop :=
  ∀ ⦃A : R.Alg⦄ (x : (Y.space.red s).space A) a h,
    (Y.space.red s).mem (Y.act.act a x.1 h)

namespace Shelters
variable {s : Set Y.space.Pt} (h : Y.Shelters s)

def patchAct : Reframe O.level ((Y.space.red s).ι ≫ Y.input) where
  act a x k := ⟨_, h x a k⟩
  app_act _ _ _ := Y.act.app_act ..
  map_act _ _ _ _ := Subtype.ext (Y.act.map_act ..)
  act_one _ := Subtype.ext (Y.act.act_one _)
  act_mul _ _ _ ha hb := Subtype.ext (Y.act.act_mul _ _ _ ha hb)

lemma equivariant : h.patchAct.Equivariant Y.act (Y.space.red s).ι :=
  Reframe.equivariant_mk (fun _ => rfl) (fun _ _ _ => rfl)

/-- Reduced restriction as a special stage. -/
def piece : Special O :=
  ⟨_, _, _, h.patchAct, h.equivariant.trans Y.equivariant⟩

def map : Map (.refl O) h.piece Y :=
  ⟨_, rfl, h.equivariant⟩

lemma cart : h.map.equivariant.map.Cart :=
  h.map.equivariant.actor_cart

end Shelters
end Special

class ShelterAPI (S : Shape R) : Prop where
  component {O : Layer S} {Y : Special O} {s : Set Y.space.Pt} (hy : Y.Valid) :
    s ∈ irreducibleComponents Y.space.Pt → Y.Shelters s
  valid {O : Layer S} {Y : Special O} {s : Set Y.space.Pt} (h : Y.Shelters s) (hy : Y.Valid) :
    IsClosed s → h.piece.Valid

namespace Special
variable [ShelterAPI S] {s : Set Y.space.Pt}

lemma Valid.shelters_component (hy : Y.Valid) (hs : s ∈ irreducibleComponents Y.space.Pt) :
    Y.Shelters s :=
  ShelterAPI.component hy hs

lemma Shelters.valid (h : Y.Shelters s) (hy : Y.Valid) (hs : IsClosed s) :
    h.piece.Valid :=
  ShelterAPI.valid h hy hs

end Special
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
