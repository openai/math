module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Sonar
public import OAI.NumberTheory.Langlands.Probe.ComparisonAPI
import OAI.NumberTheory.Langlands.Probe.Travel
import OAI.NumberTheory.Langlands.Price.Compare

/-!
# Postcomposing probe coefficients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Probe

variable {C D E : DGCat.{0}}

abbrev dialTap (d : ℕ) (C : DGCat.{0}) (x : ℚ) : Strict (axle d C) C :=
  vert C (Probe.corner (one d) (pt x))

def pipeTap (d : ℕ) (f : C ⟶ D) (x : ℚ) :
    (pipe d f).h ⋙ tap d D x ≅ tap d C x ⋙ f.h :=
  (Functor.isoWhiskerLeft _ (dialTap d D x).hArr.symm) ≪≫
    (DMap.hComp _ _).symm ≪≫
    eqToIso (congrArg DMap.h (DMap.diag_vert ..)) ≪≫
    DMap.hComp _ _ ≪≫
    Functor.isoWhiskerRight (dialTap d C x).hArr _

def objPipeTap (d : ℕ) (f : C ⟶ D) (x : ℚ) (A) :
    (tap d D x).obj ((pipe d f).obj A) ≅ f.obj ((tap d C x).obj A) :=
  (pipeTap d f x).app A

def pipeComp (d : ℕ) (f : C ⟶ D) (g : D ⟶ E) :
    (pipe d (f ≫ g)).h ≅ (pipe d f).h ⋙ (pipe d g).h :=
  eqToIso (congrArg DMap.h (DMap.diag_comp f g _)) ≪≫ DMap.hComp _ _

def objPipeComp (d : ℕ) (f : C ⟶ D) (g : D ⟶ E) (A) :
    (pipe d (f ≫ g)).obj A ≅ (pipe d g).obj ((pipe d f).obj A) :=
  (pipeComp d f g).app A


def pipeRep (d : ℕ) (f : C ⟶ D) :
    (pipe d f).h ≅ (f.rep.post (axleK d)).h :=
  DMap.hMk _

lemma display_pipe [PricingAPI] [ComparisonAPI]
    [Stable C] [Stable D]
    {R : Drum C} {S : Drum D} {f : C ⟶ D} (h : R.P.Display S.P f.h)
    (d : ℕ) (z : ℍ) :
    (R.sound d z).Display (S.sound d z) (pipe d f).h := by
  have k := price_display_post (P := ⟨_, R.full⟩) (Q := ⟨_, S.full⟩)
    (F := f.rep) h (one d) (here_mem z)
  exact k.of_iso (pipeRep d f).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
