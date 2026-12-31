module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stoke.API
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Zoning

/-!
# Row criterion using stages
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stoke

open AG Space PressureRoots

variable {R : Roster} {S : Shape R} {A : Ordnance S} {X : A.Rig}

public theorem StageLaw.safe
    (k : StageLaw X) {C : X.farm.Crop} (z : Zoned X C)
    {I : Set C.ι} {J}
    (p : ∀ i ∈ I, ∃ x, ptMap X.farm.spIncl x = (C.row i).center ∧ Beacon X J x) :
    Safe X C I J := by
  choose x e b using p
  refine z.fuel (.cover ?_ (fun i : I => k.sound (b _ i.2)))
  rintro y ⟨i,hi,d⟩
  rw [← e i hi] at d
  exact Set.mem_iUnion.mpr ⟨⟨i,hi⟩,d⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stoke
