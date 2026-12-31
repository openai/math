module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Brilliance
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Gap
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Invitation
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Career
public import OAI.NumberTheory.Langlands.PaymentCollect

/-! # Ordinary gap across a shine -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open Supply Emission PIT XP

set_option autoImplicit false

class Leap : Prop where
  across
      [Serre.Available.{0}] {I J : Type} {K : Ac.{0}} [Tensor K]
      {S : Theme I} {T : Theme J} {x : Years K S} {y : Years K T}
      {U : UFrame I} {V : UFrame J} {b : U.Branch V}
      {k : Shift x b y} {p q s F a t u m n r}
      (h : Shine k p q s F a t u m n r)
      {c : Seal.Mode} (up : c.up)
      {w : (x.scene U F m).seed.Obj} (ord : Ordinary w)
      {z : ℚ} (hz : 0 ≤ z)
      {g : (y.venue V c F n).C.Obj → ℂ}
      (chg : IsCharge (C := (y.venue V c F n).C.triCat) g) :
    ∃ w' : (y.scene V F n).seed.Obj, Ordinary w' ∧
      gap x U p s c F m w (brow t m z) (((bareDepot K c).emit k F m n).collect r g) =
        r⁻¹ • gap y V q s c F n w' (brow u n z) g

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
