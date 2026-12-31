module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Unwind
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Translate

/-!
# Undo on fine tests
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WT

open Filter _root_.Topology Set Setting
variable {R : Roster} {D : Setting R}

def retreat (j : R.JAll) (x : D.CoinProbe) : D.CoinProbe :=
  ⟨oldLevel j x.V,undo D j x.plaque⟩

lemma retreat_one (x : D.CoinProbe) : retreat 1 x = x := by
  rcases x with ⟨V,c⟩
  have h : oldLevel 1 V = V := by ext; simp [oldLevel]
  simp [retreat,h,undo_one]

lemma tendsto_retreat (j : R.JAll) :
    Tendsto (retreat j) D.fine D.fine := by
  rintro _ ⟨s,h,O,k,z,g⟩
  let e := (Homeomorph.mulLeft j).trans (Homeomorph.mulRight j⁻¹)
  have he : e 1 = 1 := by change j * 1 * j⁻¹ = _; simp
  refine ⟨e '' s,?_,newPatrol j O,k.image e.continuous,?_,?_⟩
  · rw [← he]; exact e.isOpenMap.image_mem_nhds h
  · rintro _ ⟨i,hi,rfl⟩ a
    change R.pitch (j a * i a * (j a)⁻¹) = 0
    rw [Ground.pitch_mul,Ground.pitch_mul,z i hi a,Ground.pitch_inv]; omega
  · intro V co b c hc
    refine g (oldLevel_co j co) ?_ (undo_coin j Subset.rfl hc)
    intro i hi
    obtain ⟨k,hk,hk'⟩ := b (show e i ∈ V from hi)
    rwa [← e.injective hk']

end WT
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
