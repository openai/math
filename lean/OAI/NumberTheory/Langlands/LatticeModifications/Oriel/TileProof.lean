module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Skating
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Eyepiece.Bridge.Cross
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw

/-! # Tile from slide seams -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open PIT XP

variable [Skating] [Recoil] [CastLaw] [Service] [MonocleAPI] [OpenWater] [HarborCore]
  [CanvasLaw] [DayLaw] [WhAPI] [PackLaw] [Test.RFLaw]

-- Station composites.
set_option backward.isDefEq.lazyProjDelta false

theorem tileProof : TileAPI where
  tiles _ _ c := by
    intro c' F m G n _ aug ad j _ _ _ _ pt i w P Q _ _ f g hf hg overlap
    obtain ⟨_,_,_,z,hb,hg,rfl⟩ := hg
    obtain ⟨_,_,_,u,hb',_⟩ := (id hf)
    have age := hb'.choose_spec.age
    obtain ⟨_,_,_,⟨k⟩⟩ := Skating.skate age hb aug j
    have pr := age.polished.toProduction
    obtain ⟨v⟩ := MonocleAPI.get hb
    refine (k.bridge c w pr).cross v pr (hb'.valid c u).staffed hb ?_ ad pt i hf hg
    obtain ⟨_,tw,eq⟩ := overlap
    exact k.reaches_twin c w pr v
      (k.reaches c w pr v ((k.exhibit c w pr).has_slot hb')
        aug.face age.nonempty hb.choose_spec.lit.pos hb.life.polished.toStocked
        (by obtain ⟨h,_⟩ := hg; exact h)
        (Recoil.reissues age hb aug j k w eq))
      ⟨tw.2,tw.1⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
