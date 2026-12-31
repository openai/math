module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Spar
public import OAI.NumberTheory.Langlands.AG.VDivBasic
public import OAI.NumberTheory.Langlands.AG.GD.Discrete

/-! # Vertical charge with compatibility along a spar -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck

open AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
  {Y : Deck O σ}

def bareParam (Y : Deck O σ) : Parameter (GD.discrete Y.space) where
  val x := core.proj R.p _ (Y.t.app x)
  map φ x := by
    rw [Y.t.naturality]
    exact congrArg (fun h ↦ h.hom (Y.t.app x)) (core.map_proj R.p φ).symm
  inv h := by rw [h.src.symm.trans h.tgt]

/-- A vertical divisor representative, with an action on its special-fiber
line and an isomorphism over `P` lifting that action. -/
structure VCharge (P : Y.Spar) where
  total : VLine Y.bareParam
  special : ELine Y.special.gd
  iso : (total.line.val.pull Y.spIncl).sheaf ≅ special.val.sheaf
  carry : (total.line.val.pull P.src).sheaf ≅ (total.line.val.pull P.tgt).sheaf
  frame {A} (w : P.space A) (hx hy) :
    carry.hom.app w (total.frame (P.src.app w) hx).vec =
      (total.frame (P.tgt.app w) hy).vec
  agree {A} (w : P.space A) (x y : Y.special.space A)
      (hx : P.src.app w = Y.spIncl.app x) (hy : P.tgt.app w = Y.spIncl.app y)
      (h : Y.special.gd.Edge (P.arr.app ⟨(w,x),hx⟩) x y)
      (m : total.line.val.sheaf.obj (P.src.app w)) :
    iso.hom.app y
      (total.line.val.sheaf.map (𝟙 A) (by rw [Space.map_id]; exact hy) (carry.hom.app w m)) =
    special.sheaf.act h (iso.hom.app x
      (total.line.val.sheaf.map (𝟙 A) (by rw [Space.map_id]; exact hx) m))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck
