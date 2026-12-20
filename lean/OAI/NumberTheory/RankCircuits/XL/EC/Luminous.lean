module

public import OAI.NumberTheory.RankCircuits.XL.EC.Lamp
public import OAI.NumberTheory.RankCircuits.XL.EC.Shoal
public import OAI.NumberTheory.RankCircuits.XL.EC.Chest

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

open Reef

theorem luminous [Ledge] [Geometry] {E : WeierstrassCurve ℚ}
    [E.IsShortNF] [E.IsElliptic]
    (n : ¬ Clear p3 E) (m : ¬ Clear p5 E) :
    Beacon E := by
  have := lowTide
  intro F _ _ l
  rcases treasure n m with ⟨a,r,b⟩|h|h
  · exact shellLight a r b l
  · exact Garnet.light h l
  · exact Jasper.light h l
