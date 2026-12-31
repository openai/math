module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Slide

/-! # Mounting the paid plate in a common frame -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Slide
open _root_.CategoryTheory DG Lab Probe

variable {ι κ σ : Type} [Fintype σ] {d : σ → ℕ} {s : Stencil σ ι} {t : Stencil σ κ}
variable {L : Lab ι} {U : Studio ι} {V : Studio κ} {m : Seal.Mode}
variable {P : U.test.Pencil d s} {Q : V.test.Pencil d t}
variable {A : Mint V.heart} {α : AF U.heart.C V.heart.C}
variable {e : U.seed.Map V.seed}
variable {W : Venue L}
variable {θ : ((U.stage L).sec m).C ⟶ W.C}
variable {g : V.test.Rep A.metal.C ⟶ W.C}
variable (s₀ : RollSlide P Q A α e)
    (w : ((U.stage L).gen m).post θ.h ≅ ((V.shadow A).pre e).post g.h)
    (x : U.Sightline L m (A.pull α))
    (y : PaidEye A)
    {R : Metal} {F : A.metal.C ⟶ R.C}
    {J : Light W.C R d}

variable [RoofLaw] (eqn : g ≫ J = Light.post (N := R) (Q.light A.metal) F)

-- Composite definitional equalities.
set_option backward.isDefEq.lazyProjDelta false

open CategoryTheory.Functor

def paidView (eqn : g ≫ J = Light.post (N := R) (Q.light A.metal) F) :
    (g.h ⋙ J.h) ⋙ (R.portrait d).view ≅
     ((V.test.observe A.metal.C) ⋙ (whiskeringLeft ..).obj Q.f) ⋙
       (whiskeringRight ..).obj F.h :=
  isoWhiskerRight ((g.hComp J).symm ≪≫ eqToIso (congrArg DMap.h eqn)) _ ≪≫
    Light.viaPost _ _ ≪≫
    (associator _ _ _).symm ≪≫
    isoWhiskerRight (Q.light_iso _) _

def paidLine (eqn : g ≫ J = Light.post (N := R) (Q.light A.metal) F) (a) :
    g.h ⋙ Light.trace J a ≅ trace (Q.f.obj a) A ⋙ F.h :=
  isoWhiskerRight (paidView eqn) ((evaluation ..).obj a)
def paidFrame (s₀ : RollSlide P Q A α e) (y : PaidEye A)
    (eqn : g ≫ J = Light.post (N := R) (Q.light A.metal) F) :
    Light.Frame J (((U.film P).post (A.pull α).up).post F.h)
      (((V.shadow A).pre e).post g.h) :=
  ((((y.via Q.f).pre e).restrict s₀).post F.h).ofIso
    (((V.shadow A).pre e).postIso (paidView eqn))

theorem paidFrame_hom (i a u) :
    ((paidFrame s₀ y eqn).iso i a u).hom =
      (paidLine eqn a).hom.app ((V.shadow A).obj (e.obj i)) ≫
        F.h.map ((coin y _ _ (s₀.live u)).hom ≫ (s₀.iso i a u).hom) := rfl

variable (U L m P α F)

abbrev oldLight :=
  Light.post (N := R) (U.lamp L m (A.pull α) P) F

def oldView :
    (oldLight L U m P α F).h ⋙ (R.portrait d).view ≅
      ((U.sight L m (A.pull α)) ⋙ (whiskeringLeft ..).obj P.f) ⋙
        (whiskeringRight ..).obj F.h :=
  Light.viaPost _ _ ≪≫
    (associator _ _ _).symm ≪≫
    isoWhiskerRight (U.lampSight L m _ P) _

def oldLine (a) :
    Light.trace (oldLight L U m P α F) a ≅
      U.seen L m (A.pull α) (P.f.obj a) ⋙ F.h :=
  isoWhiskerRight (oldView L U m P α F) ((evaluation ..).obj a)

variable {U L m α}
def oldFrame (x : U.Sightline L m (A.pull α)) :
    Light.Frame (oldLight L U m P α F)
      (((U.film P).post (A.pull α).up).post F.h) ((U.stage L).gen m) :=
  ((x.via P.f).post F.h).ofIso
    (((U.stage L).gen m).postIso (oldView L U m P α F))

theorem oldFrame_hom (i a u) :
    ((oldFrame P F x).iso i a u).hom =
      (oldLine L U m P α F a).hom.app (((U.stage L).gen m).obj i) ≫
        F.h.map (x.iso i (P.f.obj a) u).hom := rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Slide
