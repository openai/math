module

public import OAI.NumberTheory.Transcendence.Geo.QC.LineDuality
public import OAI.NumberTheory.Transcendence.Geo.Proj.Polynomial

/-!
# Projective-space line cohomology interface
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function


open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.PSpace

namespace QC

variable (A ι : Type) [CommRing A]

abbrev twistLine := relO1 (Sp A) ι
abbrev twistModule (d : ℤ) := (twistLine A ι).powMod d
abbrev planeSections := (prod.fst : Sp A ⨯ PSpace ι ⟶ Sp A).spSections

/-- The scalar action on twist sections (via global functions). -/
abbrev twistSectionsScalar (d : ℤ) :=
  Module.compHom (twistModule A ι d).Sections (planeSections A ι)

/-- Evaluating a homogeneous polynomial as a section of the twist. -/
def twistPoly (d : ℕ) :
    letI := twistSectionsScalar A ι d
    MvPolynomial.homogeneousSubmodule ι A d →ₗ[A]
      (twistModule A ι d).Sections :=
  letI := twistSectionsScalar A ι d
  { toFun p := LineBundle.sectionOfReg _ (poly p.1) (by
      rw [zpow_natCast]
      exact reg_poly p.2)
    map_add' p q := by
      ext x
      exact congrFun (map_add poly p.val q.val) x
    map_smul' a p := by
      ext x
      change poly (a • p.val) x =
        (prod.fst : Sp A ⨯ PSpace ι ⟶ Sp A).spCoord a x * poly p.val x
      rw [MvPolynomial.smul_eq_C_mul, map_mul, poly_C]
      rfl }

@[simp] lemma twistPoly_apply (d : ℕ) (p) (x) (u) :
    twistPoly A ι d p x u = poly p.1 x := rfl

/-- Projective-space cohomology of twists over any ring.
`vanish`: the only possible contributions are
* degree 0 if d ≥ 0;
* top degree (#ι − 1) if d ≤ −#ι;

both requiring #ι > 0. Global sections in the first case are given by
homogeneous polynomials. In positive dimension we also get duality
by multiplication. -/
structure TwistCohom : Prop where
  finite (d i : ℤ) :
    letI := (twistModule A ι d).scalar (planeSections A ι)
    Module.Finite A ((twistModule A ι d).H i)
  vanish (d i : ℤ)
    (h₀ : 0 < Nat.card ι → i = 0 → d < 0)
    (hn : 0 < Nat.card ι → i = (Nat.card ι : ℤ) - 1 → -(Nat.card ι : ℤ) < d) :
    Subsingleton ((twistModule A ι d).H i)
  poly (hn : 0 < Nat.card ι) (d : ℕ) : Bijective (twistPoly A ι d)
  duality (hn : 1 < Nat.card ι) :
    (twistLine A ι).HasDuality (planeSections A ι) ((Nat.card ι : ℤ) - 1)
      (-(Nat.card ι : ℤ))

/-- Assembly goal. -/
class PSpaceCohom : Prop where
  twistCohom (A ι : Type) [CommRing A] [Finite ι] : TwistCohom A ι

export PSpaceCohom (twistCohom)

namespace TwistCohom

variable {A ι} (h : TwistCohom A ι)

include h

lemma vanish_mid (d : ℤ) {i : ℤ} (h₀ : i ≠ 0)
    (hn : i ≠ (Nat.card ι : ℤ) - 1) :
    Subsingleton ((twistModule A ι d).H i) :=
  h.vanish d i (fun _ e => (h₀ e).elim) (fun _ e => (hn e).elim)

lemma sections_neg (hn : 1 < Nat.card ι) {d : ℤ} (hd : d < 0) :
    Subsingleton (twistModule A ι d).Sections := by
  have := h.vanish d 0 (fun _ _ => hd) (by omega)
  exact (twistModule A ι d).hZero.injective.subsingleton

lemma reg_neg (hn : 1 < Nat.card ι) {d : ℤ} (hd : d < 0)
    {s} (hs : (twistLine A ι ^ d).Reg s) : s = 0 := by
  have := h.sections_neg hn hd
  have e : (LineBundle.sectionOfReg _ s hs : (twistModule A ι d).Sections) = 0 :=
    Subsingleton.elim ..
  exact funext fun x => congrArg (fun a : (twistModule A ι d).Sections => a x ()) e

lemma reg_poly (hn : 0 < Nat.card ι) {d : ℕ}
    {s} (hs : (twistLine A ι ^ d).Reg s) :
    ∃ p : MvPolynomial ι A, p.IsHomogeneous d ∧ PSpace.poly p = s := by
  rw [← zpow_natCast] at hs
  obtain ⟨p, hp⟩ := (h.poly hn d).2 (LineBundle.sectionOfReg _ s hs)
  exact ⟨p.1, p.2, funext fun x => congrArg
    (fun a : (twistModule A ι d).Sections => a x ()) hp⟩

lemma poly_zero (hn : 0 < Nat.card ι) {d : ℕ} {p : MvPolynomial ι A}
    (hp : p.IsHomogeneous d) (e : PSpace.poly p = 0) : p = 0 := by
  suffices (⟨p, hp⟩ : MvPolynomial.homogeneousSubmodule ι A d) = 0 from
    congrArg Subtype.val this
  apply (h.poly hn d).1
  rw [map_zero]
  ext x
  exact congrFun e x

end TwistCohom

end QC
end OAI.NumberTheory.Transcendence
