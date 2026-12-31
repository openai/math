module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.SwapKit
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Abut
import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Witness
import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Tick

/-! Switches. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open PIT Filter Supply

public theorem swapProof [TowKit] [OpenWater] : SwapKit := by
  constructor
  intro I M L r _ abo trim pin
  constructor
  · intro x m c a b h k d
    refine Passage.words (Passage.moment abo h.ord.white
      (h.moment trim) (k.moment trim) ?_) h k
    rcases d with ⟨h,k⟩ | e
    · simpa [Abuts] using (Approaches.tendsto k).sub (Approaches.tendsto h)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [e] with i q; simp [q]
  · intro x b aud
    obtain ⟨m,y,c,P,z,u,l⟩ := aud.moment pin abo.pad
    obtain ⟨a,h,k⟩ := P.booking M abo.toAdjusted aud.1.white l
    refine ⟨a,m,c,h,amount z,k,Passage.match_up
      (Passage.moment abo h.ord.white (h.moment trim) z ?_) h⟩
    simpa [Abuts] using u.tendsto.sub (Approaches.tendsto k)

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
