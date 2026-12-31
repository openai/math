module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Counter
public import OAI.NumberTheory.Langlands.Rack.NatTransfer
import OAI.NumberTheory.Langlands.JensenMarks
import OAI.NumberTheory.Langlands.Tilt.TiltClosed

/-!
# Word rank law via positive signed families
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure


theorem wordRankLaw [Rack.NatTransferWorks.{0,0}] : WordRankLaw where
  rank ho joint _ s f h := by
    classical
    refine Jensen.SignedOn.rank ?_ ho joint
    induction s using Finset.induction with
    | empty =>
      simp only [pile_empty]
      exact .const 0
    | insert i s _ ih =>
      rw [Finset.forall_mem_insert] at h
      obtain ⟨hi,hs⟩ := h
      simp only [pile_insert]
      exact .sup ((hi.markOn joint.reg).signed _) (ih hs)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure

