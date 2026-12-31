module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.TariffProof.Positive
import OAI.NumberTheory.Langlands.LatticeModifications.Test.Ranked.Rank
import OAI.NumberTheory.Langlands.LatticeModifications.Test.Positive
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Plank.PlankCover

namespace OAI.NumberTheory.Langlands.LatticeModifications.Test.TariffProof

open Lab DG

public theorem supply [MoritaLaw] : Supply where
  iso h := h.iso
  gen {ι S p} h hp g := by
    refine S.generates hp.toStable (fun b => ?_)
    obtain ⟨a,l,r,u⟩ := g (S.label b)
    exact h.thick_of_rank_pos hp l (by rw [r]; exact zero_lt_one) u
  stencil {ι} _ {L z} hz := by
    obtain ⟨p,hp,h,u⟩ := Plank.exists_cover (mem_tube.mp hz)
    exact ⟨_,inferInstance,p.stencil,hp.stencil,(fun i => h i i.property),
      hp.stencil.covers u⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Test.TariffProof
