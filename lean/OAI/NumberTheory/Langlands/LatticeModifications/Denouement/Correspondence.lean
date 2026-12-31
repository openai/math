module

public import OAI.NumberTheory.Langlands.LatticeModifications.Denouement.Letter
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.BerthProof
import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee

/-!
# Writing the letter
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Denouement


open _root_.CategoryTheory DG Collapse Lab PIT Wall Chord Teller

-- Composite definitional equalities
set_option backward.isDefEq.lazyProjDelta false

variable {I D σ : Type} [AddCommGroup D] [Finite σ]
    {R : Roster} {S : Wall.Shape R} {P : Counter S σ} {M : Machine I}
    {b : Berth M D P} {n : ℕ}

open scoped NNRat

variable [BerthLaw] [CanvasLaw] [CastLaw] [ReliefAPI] [SparkLaw] [PlayLaw] [Test.PushLaw]

lemma write (u : b.On n) (p : b.Paid) (a : b.feasible) (m) :
    Letter b n a m := by
  have y := (Heart.master b.B.reader.heart).toGood
  refine ⟨u,u.studio.ready,u.studio.tiny m,u.studio.bench m,u.serving.valid p _,?_,?_,?_,?_,?_⟩
  · intro k X
    simpa only [Nat.cast_smul_eq_nsmul] using! u.handshake.flat b.mint.metal.price a (k : ℚ≥0) X
  · obtain ⟨k,g,η,v,z⟩ := u.handshake.top
    exact ⟨k,g,fun X => (Test.PushLaw.undo _ η v _ X).2 z⟩
  · change (b.scene.sec m).Leg (Berth.On.home a P.cone)
      P.footing.cone (.id _) (.id _) _ 1
    rw [← u.cone]
    exact fun _ hz => (u.studio.passport m y).quotes hz
  · exact (u.studio.look m y).gen
  · intro d
    obtain ⟨x,h⟩ := u.exists_strong m d
    exact ⟨x,h,h.square u.studio y (u.spark d)⟩


theorem letterLaw : LetterLaw := ⟨fun u p => write u p _ _⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Denouement
