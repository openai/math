module
public import OAI.NumberTheory.Langlands.RideLaw
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout.ToolsProof
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt.Cue.Plays.Shanty
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt.Pilot

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open scoped Ac
open PIT

theorem RideLaw.proved : RideLaw := by
  have := Rollout.tools
  constructor
  intro I D ι _ M F L b m _ A _ q s c valid t
  have w := t.waltz (fun x => valid.tail x)
  refine ⟨c.sit, fun {x y} f a => ?_, fun x {a d} f => t.spot x f (w.live x)⟩
  change s.map (F.line L m f) (q.c.via.map (aid a)) ≫ₐ _ = _
  rw [AF.map_aid]
  exact w.spin f a

end OAI.NumberTheory.Langlands.LatticeModifications

end
