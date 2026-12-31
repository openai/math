module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Greenery
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneTender

/-! # Greenery via scan -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open DG _root_.CategoryTheory

variable {I : Type} {M : Machine I}

namespace Playbill

variable {D ι : Type} [AddCommGroup D] {L : Lab ι} {b : ℕ}
  {B : Playbill M D ι}
  [CastLaw] [CanvasLaw]

theorem GreenThumb.cop {T} (h : B.GreenThumb T)
    (p : B.Production L b) (m : Seal.Mode) (d : D) :
    B.grove.Cooperates (((B.scene L).gen m).row d) T where
  -- Explicit graph parameters avoid expensive endpoint inference
  unit {i j} f v := p.map_iso m
    (@Graph.BoxEdge.horizontal B.grove.graph (relief B.edict.head.eff) i j f d)
    (h.unit f v d)
  agrees {i j} f g t := p.map_eq m
    (@Graph.BoxEdge.horizontal B.grove.graph (relief B.edict.head.eff) i j f d)
    (@Graph.BoxEdge.horizontal B.grove.graph (relief B.edict.head.eff) i j g d)
    (h.agrees f g t d)

theorem Production.greenery (p : B.Production L b) (m : Seal.Mode)
    {T : Turnip M} {peel G}
    (bas : B.grove.hedge.Basic) (s : B.grove.hedge.Soil)
    (cop : ∀ d, B.grove.Cooperates (((B.scene L).gen m).row d) T)
    (strong : T.Strong B.grove.hedge G peel) :
    B.grove.Greenery ((B.scene L).gen m) peel G :=
  ⟨bas,s,p.quiet m,p.plants m,_,cop,strong⟩

theorem Production.green (p : B.Production L b) (m : Seal.Mode)
    {T : Turnip M} (h : B.GreenThumb T)
    (bas : B.grove.hedge.Basic) (s : B.grove.hedge.Soil)
    (strong : T.Strong B.grove.hedge B.grove.hedge.guard False) :
    B.grove.Green ((B.scene L).gen m) :=
  p.greenery m bas s (h.cop p m) strong

end Playbill

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
