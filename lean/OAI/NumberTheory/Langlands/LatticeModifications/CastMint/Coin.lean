module
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneWitness
import OAI.NumberTheory.Langlands.LatticeModifications.CastMint
import OAI.NumberTheory.Langlands.DG.Db.Quotient
import OAI.NumberTheory.Langlands.DG.Db.Closure
import OAI.NumberTheory.Langlands.DG.DeepClose
import OAI.NumberTheory.Langlands.DG.EffTri
import OAI.NumberTheory.Langlands.ConcreteBasic

namespace OAI.NumberTheory.Langlands.LatticeModifications.CastMint

open DG

public theorem coin : CoinLaw := by
  let := Db.law
  let := roofLaw
  let := Db.base
  refine coinLaw (fun H => ⟨_, (Db.up_eq H.C).symm, ?_⟩)
  intro X a
  apply ((Db.localization H.C).kill X).2
  intro n
  have h : cpx.Acyclic ((cpx H.C).triCat.shift X n) := by
    induction n using TriCat.shift_ind
    · rwa [TriCat.shift_zero]
    · exact (cpx.acyclic_susp ((cpx H.C).triCat.susp_shift X _)).symm
  intro z f
  obtain ⟨y,g,e,r⟩ := h 0 z f
  exact ⟨y, g, Mor.epic_of_cancel (fun _ _ w => Mor.epi_cat.mp e w), r⟩

end OAI.NumberTheory.Langlands.LatticeModifications.CastMint
