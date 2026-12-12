module

public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Gm
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.RingView

/-! # Frames for the line and Gm -/

@[expose] public section
noncomputable section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Effective.AGFrame

variable {R A : Type} [CommRing R] [CommRing A]

instance frameA1 : AGFrame (A1 R) :=
  RingView.frameSpec (.poly R)

instance frameGm : AGFrame (Gm R) :=
  ofMono _ (Gm.toA1 R)

lemma arity_affineLine (R : Type) [CommRing R] : arity (A1 R) = 1 := rfl
lemma arity_gm (R : Type) [CommRing R] : arity (Gm R) = 1 := rfl

variable [IsLocalRing A]

lemma names_affineLine (a) (x : (A1 R).X.pt A) :
    names a x ↔ a = fun _ => x.evalΓ (A1.coord R) := by
  rw [A1.coord, Scheme.pt.evalΓ_global]
  rfl

lemma names_gm (a) (x : (Gm R).X.pt A) :
    names a x ↔ a = fun _ => x.evalΓ (Gm.coord R : Γ(_, _)) := by
  change names (X := A1 R) a ((Gm.toA1 R).hom.pt x) ↔ _
  erw [names_affineLine, Scheme.pt.evalΓ_pt, Gm.toA1_coord]
  rfl

end OAI.NumberTheory.Transcendence.Effective.AGFrame
