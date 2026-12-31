module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TuneNear
import OAI.NumberTheory.Langlands.LatticeModifications.LiftBox
import OAI.NumberTheory.Langlands.LatticeModifications.Tags.WittBox

/-!
# Lifting near strings
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Scene
variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}
  {d : S.Depths}

lemma Near.exists_framed {f : C.Framed} {y : C.Strings} (hy : C.Near d f.strings y)
    (hd : d.Native) :
    ∃ g : C.Framed, g.strings = y ∧ Tune.Near d (Tune.ofFramed f) (Tune.ofFramed g) := by
  have ok (i) : (C.tags i).BoxOK F.depth R.p := Tags.ofTag_boxOK ..
  choose z h k using fun i => Tags.Framed.exists_perturb (ok i) (hd i) (f i) _ (hy i)
  refine ⟨fun i => (f i).perturb F.depth (z i), funext k, Tune.near_iff.mpr (fun i => ?_)⟩
  exact Tags.Framed.perturb_box (ok i).toDepthOK (hd i) (f i) (h i)
end Scene
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
