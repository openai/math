module
public import OAI.NumberTheory.Langlands.LatticeModifications.Sightline
public import OAI.NumberTheory.Langlands.LatticeModifications.Pile

/-! # Sliding a bare receipt to a paid lamp -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Slide
open _root_.CategoryTheory DG Lab Probe

variable {ι κ σ : Type} [Fintype σ] {d : σ → ℕ} {s : Stencil σ ι} {t : Stencil σ κ}
variable {L : Lab ι} {U : Studio ι} {V : Studio κ} {m : Seal.Mode}
variable {P : U.test.Pencil d s} {Q : V.test.Pencil d t}
variable {A : Mint V.heart} {α : AF U.heart.C V.heart.C}
variable {e : U.seed.Map V.seed}

variable (A)

abbrev PaidEye :=
  (V.roll.post A.up).Frame ((V.shadow A).post (V.test.observe A.metal.C))

variable {A}

abbrev trace (p : V.test.Packet) (A : Mint V.heart) :=
  (V.test.atPacket A.metal.C p).h

def coin (y : PaidEye A) (p : V.test.Packet) (i) (u : V.roll.live i p) :
    (trace p A).obj ((V.shadow A).obj i) ≅ A.up.obj (V.roll.obj i p) :=
  (y.vertex i).iso p u
variable (P Q e α A) in
abbrev RollSlide :=
  (((V.film Q).pre e).post A.up).Match
    ((U.film P).post (A.pull α).up)

variable [RoofLaw] {W : Venue L}
variable {θ : ((U.stage L).sec m).C ⟶ W.C}
variable {g : V.test.Rep A.metal.C ⟶ W.C}

/-- Rigidity including the framing isos on each side. -/
structure Window (s₀ : RollSlide P Q A α e)
    (w : ((U.stage L).gen m).post θ.h ≅ ((V.shadow A).pre e).post g.h)
    (x : U.Sightline L m (A.pull α))
    (y : PaidEye A)
    (R : Metal) (F : A.metal.C ⟶ R.C)
    (J : Light W.C R d) where
  old : θ ≫ J = Light.post (N := R) (U.lamp L m (A.pull α) P) F
  new : g ≫ J = Light.post (N := R) (Q.light A.metal) F
  plain (a) :
    θ.h ⋙ Light.trace J a ≅ U.seen L m (A.pull α) (P.f.obj a) ⋙ F.h
  paid (a) : g.h ⋙ Light.trace J a ≅ trace (Q.f.obj a) A ⋙ F.h
  square (i a) (u : (U.film P).live i a) :
    (plain a).hom.app (((U.stage L).gen m).obj i) ≫
        F.h.map (x.iso i (P.f.obj a) u).hom =
      (Light.trace J a).map (w.hom.app i) ≫
        (paid a).hom.app ((V.shadow A).obj (e.obj i)) ≫
        F.h.map ((coin y (Q.f.obj a) (e.obj i) (s₀.live u)).hom ≫ (s₀.iso i a u).hom)

end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Slide
