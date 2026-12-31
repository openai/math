module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.ReserveSupply
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Cured
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.TesterPioneer
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Cruise

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits DG Supply Cube

theorem combine [RoofLaw] : Theorem where
  good w :=
    let o := reserves w.basic
    good w o (Course.basics_full _) (rising_full w o)
  verified b r v g := valid_verified b r v g
  voyage w v g := valid_sailing w (reserves w.basic) v g
  cruise w v := cruise w (reserves w.basic) v
  cure w h := cured w (reserves w.basic) h
  pioneer b := pioneer (reserves b) b

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
