module

public import OAI.NumberTheory.Transcendence.Deep.Tray.Gr
public import OAI.NumberTheory.Transcendence.Deep.Tray.U
public import OAI.NumberTheory.Transcendence.Geo.QC.BaseChange
public import Mathlib.RingTheory.Localization.Module

/-!
# Localization properties of U (specification)

We hold the base tray fixed, assumed safe at the given level. Consider
a strict localization morphism of the residue input.

* `U.GrLocality`: associated graded cohomology localizes (unconditionally
  on what denominators).
* `U.ConstLocality`: if localizing along constants of the base, full
  cohomology localizes.

The maps of U used for these properties are just `U.map`. For brevity
we write `U.mapOver` and `U.cxScalar`, `U.scalarGr` for the scalar actions
(with the usual ℤ caveat).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tray.U

universe b u v u' v' r

section
variable {B B' : Tray} {P Q : PLRing}
    {f : B.res.Hom P} {g : B.res.Hom Q}
    {L L' : ℕ∞} {R : Type*} [Ring R]

/-- Same base, same length. -/
abbrev mapOver (L : ℕ∞) (p : P.Hom Q) (h : p.comp f = g) :
    (B.U L f).Hom (B.U L g) :=
  map le_rfl (.id B) p (by rw [h, Hom.id_res]; rfl)


abbrev cxScalar (L : ℕ∞) (f : B.res.Hom P) (a : R →+* B.constants) :
    (B.U L f).cx.Scalar R :=
  (B.U L f).scalar ((base L f).constants.comp a)

lemma mapOver_linear (L : ℕ∞) (p : P.Hom Q) (h : p.comp f = g)
    (a : R →+* B.constants) :
    letI := cxScalar L f a
    letI := cxScalar L g a
    (mapOver L p h).cx.Linear R :=
  (mapOver L p h).linear fun x => Subtype.ext (map_base_f0 (le_refl L) (.id B) p
    (by rw [h, Hom.id_res]; rfl) (a x) (f := f) (f' := g))

abbrev scalarGr (L : ℕ∞) (f : B.res.Hom P) (i : ℕ) :
    ((B.U L f).gr i).Scalar P.A :=
  (B.U L f).grScalar i (residue L f).ring

lemma map_semilinear_gr {f' : B'.res.Hom Q}
    (le : L' ≤ L) (b : B.Hom B') (p : P.Hom Q)
    (h : p.comp f = f'.comp b.res) (i : ℕ) :
    letI := scalarGr L f i
    letI := scalarGr L' f' i
    ((map le b p h).gr i).Semilinear p.ring :=
  (map le b p h).gr_semilinear p.ring (map_residue_ring le b p h) i

/-- Map sending the same constants into the input ring. -/
abbrev constTo (f : B.res.Hom P) (a : R →+* B.constants) : R →+* P.A :=
  f.ring.comp (B.red0.comp (B.constants.subtype.comp a))

lemma constTo_compat (L : ℕ∞) (f : B.res.Hom P)
    (a : R →+* B.constants) (x : R) :
    (B.U L f).red0 (((base L f).constants.comp a) x) =
      (residue L f).ring (constTo f a x) :=
  ((base L f).res_red_ring (a x)).symm.trans
    (PLRing.Hom.congr_ring (comm L f).symm (B.red0 (a x)))

end

/-- Associated graded cohomology localizes. -/
class GrLocality : Prop where
  isBC {B : Tray.{b}} {P : PLRing.{u,v}} {Q : PLRing.{u',v'}}
    {f : B.res.Hom P} {g : B.res.Hom Q} {L : ℕ∞}
    (p : P.Hom Q) (h : p.comp f = g) (M : Submonoid P.A)
    (hl : letI := p.ring.toAlgebra; IsLocalization M Q.A)
    (hp : p.log.IsStrict) (hs : B.Safe L)
    (i : ℕ) (n : ℤ) :
    letI := scalarGr L f i
    letI := scalarGr L g i
    IsBC p.ring (((mapOver L p h).gr i).H n)

/-- Full cohomology localizes along constants. -/
class ConstLocality : Prop where
  isLocalized {B : Tray.{b}} {P : PLRing.{u,v}} {Q : PLRing.{u',v'}}
    {f : B.res.Hom P} {g : B.res.Hom Q} {L : ℕ∞}
    {R : Type r} [CommRing R] (a : R →+* B.constants)
    (p : P.Hom Q) (h : p.comp f = g) (M : Submonoid R)
    (hl : letI := p.ring.toAlgebra; IsLocalization (M.map (constTo f a)) Q.A)
    (hp : p.log.IsStrict) (hs : B.Safe L) (n : ℤ) :
    letI := cxScalar L f a
    letI := cxScalar L g a
    IsLocalizedModule M ((mapOver L p h).cx.HLinear (mapOver_linear L p h a) n)

end OAI.NumberTheory.Transcendence.Tray.U
