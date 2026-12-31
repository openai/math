module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.MicProof
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.OnePrice
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
import OAI.NumberTheory.Langlands.Cuts.IntegralEuler

/-! # One-price calibration cord via vault -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open DG _root_.CategoryTheory

open Emission PIT Supply

section
variable {A B : DGCat.{0}} [Stable A] [Stable B] {P : Price A.triCat} {G : Graph}

-- Short-region argument as SceneWitness.
lemma Short.noNeg {Y : G.Rep B.Obj} (h : Short Y) (i j) :
    B.NoNeg (Y.obj i) (Y.obj j) := by
  rw [DGCat.noNeg_shift]
  obtain ⟨Q,x,y⟩ := h i j
  intro n hn
  have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
  have l := Q.low_mono ((Q.low_shift_int n).mpr y.2)
    (show _ ≤ -1/4 by linarith)
  have w := Q.orth x.1 l
  exact ⟨fun a b => (w a).trans (w b).symm⟩

lemma cord_bonded {X : G.Rep A.Obj} (h : P.Bonded X) : Cord P X := by
  intro B _ Q F F' _ _ c f f' s p
  obtain ⟨u,r⟩ := h.lift_iso (F := F.rep) (G := F'.rep) c.directComplete
    f.bounded f'.bounded s.noNeg p
  exact ⟨isoH u,r⟩

end

theorem micLaw [DayLaw] [CanvasLaw] [CastLaw] [Shuttle.TicketLaw]
    [Forge.DialLaw] [RoofLaw] :
    MicLaw where
  current h := by
    apply current h
    intro z t
    let a := h.choose_spec
    have c := (a.prod.valid.ready.seated .direct t).direct (by trivial)
    apply cord_bonded
    exact a.gift.bonded t c

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
