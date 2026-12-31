module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift.Snapshot.SeeBurn
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Blink
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Loud
import OAI.NumberTheory.Langlands.LatticeModifications.Pane

/-!
# The bare service from recordings
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open _root_.CategoryTheory DG PIT _root_.Filter
open scoped Ac

open Supply Lab

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
variable {F G : Face} {m : S.Records} {n : T.Records} {r : ℝ}

variable [HallLaw] [DayLaw] [CanvasLaw] [CastLaw] [Test.RFLaw]
variable [Bare.Hand] [PairMintLaw] [Forge.DialLaw]

theorem ringing [SealLaw] (K : Ac.{0}) [Tensor K] (c : Seal.Mode) :
    Bell K c where
  detects h w := (h.dense w c).detects
  emits h := by
    obtain ⟨z⟩ := h.snapshot (Face.daylot_ok (fun _ => id))
    exact z.emits h (z.ok h) (Face.window_covers _) (Face.window_enters _) c

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
