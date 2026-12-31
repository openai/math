module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BG
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Backdrop.GenActor

/-!
# Identification of the seam actor
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AlgebraicGeometry.Langlands

open Shape

variable {R : Roster} {S : Shape R} {O : Layer S} {X : Special O}
  {D : CFF.FunctionField R.k} {T : Finset D.Places}

lemma Badge.transfer_act {A : R.Alg} (x : Badge S A) {a : S.Actor ⊤ A} (h : a.Fits 0) :
    x.score.Transfer (x.act a h).score (Changes.map (R.unjet A) a) :=
  ⟨Changes.Fit.map h _ (fun j => S.rationalClutch.unjet j.1 j.2),fun _ => (x.score_act ..).symm⟩

lemma BG.genActor_seam (b : BG X D T) (w) :
    b.backdrop.genActor w = Changes.map (R.unjet D.Gen) (b.seam w) := by
  apply (b.backdrop.genActor_spec w).unique
  change Score.Transfer (b.main.score.map (D.regGen T).hom.toRingHom)
    ((b.sat w).score.map (D.locGen w).hom.toRingHom) _
  rw [← RootPt.score_map, ← RootPt.score_map, ← b.compat]
  exact Badge.transfer_act _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
