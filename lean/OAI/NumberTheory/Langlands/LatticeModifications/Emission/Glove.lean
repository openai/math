module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EnlargeLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.RF
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Dial
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Enlarges.Ribbon
import OAI.NumberTheory.Langlands.LatticeModifications.Pane
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Painting.Ferrule
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Realizing enlargement
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply PIT _root_.Filter ArithmeticShtukas.Galley _root_.CategoryTheory DG
open scoped Ac

namespace Years

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {I : Type}
  {S : Theme I} {x : Years K S} {U : UFrame I} {a b : x.Layouts}
variable {p : x.Buttons} {s : ℕ → ℕ} {c : Seal.Mode} {F : Face} {m : S.Records}

variable [Forge.DialLaw] [DayLaw]

private theorem ticket (h : x.Enlarges U a b p s F m) :
    Nonempty (TillLink (((x.resize a).stage U).bill F m) (((x.resize b).stage U).bill F m)
      ((h.toGrowth.includes F m).seeds F.plainHead.eff) F.cone (.id _) 1) := by
  obtain ⟨z,u,v⟩ := h.ribbon (Face.daylot_ok (A := F) (fun _ => id))
  have i := h.src.choose_spec.polished
  have j := h.tgt.choose_spec.polished
  exact (x.outline U F m).ferrule h.toGrowth (s := F.window F) u v i.toStocked j.toSetup
    F.window_covers F.window_enters

end Years

theorem realizeEnlarge [DayLaw] [Forge.DialLaw] [CanvasLaw] [CastLaw] [Test.RFLaw] :
    EnlargeLaw where
  points h c := by
    unfold Years.enlarge
    rw [Years.enlargeRep_eq _ _ _ _ _ _ _ h.toGrowth]
    exact (Years.ticket h).some.points h.src.choose_spec.polished h.tgt.choose_spec.polished
      c c (Lab.Chart.admits _ (Lab.Route.enters_id _)) le_rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
