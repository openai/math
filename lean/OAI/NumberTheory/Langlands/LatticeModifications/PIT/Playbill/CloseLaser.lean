module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill.Laser
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill.Crystal
import OAI.NumberTheory.Langlands.LatticeModifications.BrightClose
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea

/-! # Laser closures -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill

variable [Serre.Available.{0}]
  {I D ι : Type} [AddCommGroup D] {M : Machine I}
  {B : Playbill M D ι} {o : Office M D} {b : ℕ}

theorem facet (s : B.Stocked b) (v : B.Sent o) : B.Facet := by
  let := haveCastLaw
  let := openWater
  exact facet_of s v

theorem laser (s : B.Stocked b) (v : B.Sent o)
    {Y : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Mint B.reader.heart} {r} (h : Y.Good r) (p) :
    B.Laser Y p := by
  let := haveCanvasLaw
  let := haveCastLaw
  exact laser_of s (glint s v h) (facet s v)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill
