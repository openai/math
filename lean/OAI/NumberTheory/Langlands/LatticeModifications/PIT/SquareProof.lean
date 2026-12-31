module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CashAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.SquareNull
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict.Basic.WindBoard
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict.Basic.Bend

/-! # The relief square -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open _root_.CategoryTheory Limits DG Cube

theorem squareAPI [RoofLaw] : SquareAPI where
  apart {I D ι} _ {M e} d := by
    intro T h a b C _ X k p
    let F : e.Packet ⥤ C.Obj := T.gen ⋙ X.h
    have k' (j t) : F.map ((h.leans.fly (a j)).app t) = 0 := by
      have g := k j t
      rw [h.bends.relief (a j)] at g
      exact g
    let s : Vtx 2 := fun i => i == 0
    have z : level s = 1 := by decide +revert
    change IsZero (F.obj p)
    apply IsZero.of_iso _ (F.mapIso (h.slack a p s).symm)
    refine T.square_null X _ (h.tide_null a (e.lean p _) b) ?_ s z
    intro r t g f
    obtain ⟨j,u⟩ := g.step
    change F.map ((h.tide a _).map f) = 0
    rw [h.tide_step a _ u]
    erw [F.map_comp,k',zero_comp]

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
