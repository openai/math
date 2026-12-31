module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Last
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Chrome
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.Cuts.CohExact
import OAI.NumberTheory.Langlands.TriCat.TriBiprod

/-! # Heart-action, cast of a film seed -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open CategoryTheory
open scoped Ac
variable {R : Route} {h : Colors (R.X 0)} {P : Partner (R.X 0) R.f}


/-- Color changes give priced endofunctors. -/
structure Spin {R : Route} (h : Colors (R.X 0)) : Prop where
  disp (σ) : (R.Q 0).Display (R.Q 0) (h.act σ)

namespace Spin
variable (b : Spin h) (σ : h.Index)

include b in
lemma additive : (h.act σ).Additive := (b.disp σ).exact.additive

@[instance_reducible]
def on (b : Spin h) (σ : h.Index) : AF R.D R.D :=
  letI := b.additive σ
  Cuts.heartAF _ (fun _ v => ⟨(b.disp σ).high v.1,(b.disp σ).low v.2⟩)

lemma exact : (b.on σ).Exact :=
  letI := b.additive σ
  Cuts.heartAF_exact (b.disp σ).exact _

lemma rank (X) : (R.Q 0).sine R.f (b.on σ X) = (R.Q 0).sine R.f X := by
  rw [Price.sine_apply, Price.sine_apply]
  exact congrArg _ ((b.disp σ).charge _)

end Spin

namespace Film

variable {E : R.LastEdge} (F : Film E P h) (b : Spin h) (σ : h.Index)

def cast (U : Coals₀ (R.X 1)) (pos : (R.Q 0).Ioc R.f (R.f+1) (E.L.obj U.val)) :
    IsoA (P.op (F.A σ U) F.B) (b.on σ (R.H (E.L.obj U.val))) :=
  IsoA.trans (.heart (F.iso σ U)) ((b.on σ).iso ((R.Q 0).Hiso R.f ⟨_,pos⟩))

end Film
end OAI.NumberTheory.Langlands.LatticeModifications.Replay
