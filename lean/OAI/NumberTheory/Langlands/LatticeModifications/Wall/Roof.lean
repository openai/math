module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Gutter
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedLocal
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RainSpout.Spout
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Lifeguard
import OAI.NumberTheory.Langlands.LatticeModifications.JetLift
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Inspection
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RainDrops

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Rain

variable {R : Roster} {S : Shape R}


lemma rainGutters (R : Roster) [LocalMarkerAPI R.p R.k R.n R.E]
    (hw : ∀ S : Shape R, S.Watch) : Gutters R where
  watch := hw
  rise {S} _ _ _ := S.climb le_top _
  cover {S} _ _ x := by
    obtain ⟨B,hB,φ,h,h',i,e⟩ := S.inspect x
    exact ⟨B,hB,φ,ffQuot h h',i,e⟩
  ratio {_} P {i j} e := by
    obtain ⟨g,h⟩ := Inspector.smul_field j i P.isField e.symm
    exact ⟨g,h.symm⟩
  bridge P := RainSpout.bridge (fun _ _ => (JetRing.isUnit_iff _ _).mpr) P

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
