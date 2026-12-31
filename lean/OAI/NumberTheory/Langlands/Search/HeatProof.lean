module

public import OAI.NumberTheory.Langlands.Search.Ignite
import OAI.NumberTheory.Langlands.Search.BridgeClosure
import OAI.NumberTheory.Langlands.Search.LiftPair
import OAI.NumberTheory.Langlands.PrismScore
import OAI.NumberTheory.Langlands.BTEnergy
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.Score.Bounds

/-!
# Paying lift by a near-coincidence
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Search
open BT

public theorem heatResults : HeatResults where
  paid {L X} _ _ _ _ _ _ _ {o S Y} _ _ _ _ _ _ _ _ _ _ _ {P Q _ _ H T Λ _ α err f g} h he := by
    obtain ⟨hf,hg,ha,hd⟩ := he
    have lift {f} (hb : Score.Bounded f) :
        Q.Sends ((H f).scale α) (T (P.send (f.scale α))) := by
      rw [h.send (hb.scale _), ← h.scale hb.l2]
      exact Q.sends (h.l2 (hb.scale _).l2)
    have bd {f} (hb : Score.Bounded f) : IsScalarBound o (P.send (f.scale α)) := by
      obtain ⟨_,_,hr⟩ := (hb.scale α).exists_inRange
      exact ⟨_,(P.sends_bounded (hb.scale _)).bounds hr⟩
    have := bridgeResults
    refine BridgeResults.paid Q (h.l2 hf.l2) (h.l2 hg.l2) ha (lift hf) (lift hg)
      ((gap_le_d₂ ..).trans ?_)
    rw [Q.mass, show rk (⊤:S) = 1 from h.den_one, Real.sqrt_one, one_mul,
      d₂_comm,h.dist (bd hf) (bd hg),
      div_le_iff₀ (mul_pos (Real.sqrt_pos_of_pos h.den_pos) h.pos)]
    exact hd.trans (le_of_eq (by ring))

end OAI.NumberTheory.Langlands.Search
