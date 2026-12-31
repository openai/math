module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Cordon
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.HingeAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.AirDay
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BrookeAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.RateAPI

/-!
# Zoning on the ordinary belt
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space Crewed Shape PressureRoots

variable {R : Roster} {S : Shape R} {A : Ordnance S}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  [AreaAPI R] [BrookeAPI R] [RowsAPI R.k] [RateAPI S] [AirAPI S] [ClimateAPI S]
  [LandAPI S] [DeltaAPI R.toGround]

lemma Ordnance.Forge.cordon (h : A.Forge) {ν} (v : A.D.Balanced ν) :
    Cordon A (A.belt ν).crop := by
  refine PressureRoots.cordon (h.minted v) ?_ ?_
  · intro X x min
    rw [Layer.fdim, X.O.overhead_eq, HasDim, dimBound_natCast]
    exact_mod_cast X.nice.climate.pure_sp X.nice.pure x min
  intro X Y a ls hl p
  have := h.nz X
  have := h.nz Y
  exact (h.skiff X).clipped (h.skiff Y) a.farmMap a.unit a.map.over rfl
    (h.minted v X).valid (h.minted v Y).valid (RateAPI.rises _)
    (RateAPI.rise X.nice.layer Y.nice.layer a.reads v)
    ls hl p _ (fun _ _ _ => Iff.rfl)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
