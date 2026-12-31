module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.Float
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ribbon

/-!
# Above the crest
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


namespace Emission.Years.Age

open PIT Supply

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} {U : UFrame I}
variable {x : Years K T} {p : x.Buttons} {s : ℕ → ℕ}
variable {m : T.Records} {F : Face} {d : Deck U}
variable [Bare.Hand] [Forge.BurstLaw] [OpenWater]

theorem keystone (a : x.Age U p s d F m) :
    Keystone (x.edict m U F) (bareOffice F (x.viewer m)) := by
  have reg := (Bare.Hand.ready (v := x.viewer m) a.dock).fluent.regular
  refine ⟨a.basic, rfl, ?_, a.rise, a.aboard, a.floor, reg, ?_,
    a.aboard.sail.basisApproval _ rfl _ a.basic.heading reg, Office.approves_orders⟩
  · intro v w i j hv hw e
    refine ⟨funext fun c => ?_, Subsingleton.elim _ _⟩
    by_cases h : c ∈ F
    · exact congrFun e ⟨c,h⟩
    rw [hv c h, hw c h]
  · refine ⟨F.extend 1, fun t ht => ?_⟩
    have pos : F.White (t • (F.extend (1 : F → ℚ))) := by
      rw [← map_smul]
      apply F.plainHead_valid.live_of_pos (a := 0) (F.supports_extend _)
      change F.cone.Pos (Lab.qr (F.pack _))
      rw [F.pack_extend]
      intro i
      change 0 < (↑(t * 1 : ℚ):ℝ)
      positivity
    exact ⟨pos, reg.anti (a := 0) (b := 0) pos pos trivial false⟩

end Emission.Years.Age

end OAI.NumberTheory.Langlands.LatticeModifications
