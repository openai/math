module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgScheme
public import OAI.NumberTheory.Transcendence.Geo.QC.LineDuality

/-!
# Line bundles on complete intersections

Defines the hyperplane line on the associated scheme. Specifies its
cohomology calculation for good complete intersections.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI

namespace Eqns

variable {P : Format} {R A : Type} [CommRing R] [CommRing A] (f : Eqns P R)

open Limits

/-- For convenience, the projective embedding as a scheme morphism
(with product codomain). -/
abbrev project : f.scheme.X ⟶ Sp R ⨯ PSpace P.J := f.ι.hom

lemma project_fst : f.project ≫ prod.fst = f.scheme.π := f.ι.over

/-- Hyperplane line bundle of the projective embedding. -/
def O1 : f.scheme.X.Line := f.project.lineMap (PSpace.relO1 _ _)

/-- Coordinate sections. -/
def coord (j : P.J) : f.scheme.X.Raw := f.project.rawMap (PSpace.relX _ j)

theorem generates_coord : f.O1.Generates f.coord :=
  (PSpace.generates_relX ..).pull f.project

theorem reg_coord (j : P.J) : f.O1.Reg (f.coord j) :=
  (PSpace.reg_relX _ j).pull f.project

/-- Evaluate at the coordinates. -/
def pol : MvPolynomial P.J R →+* f.scheme.X.Raw := f.scheme.π.polyRaw f.coord

open MvPolynomial

@[simp] theorem pol_C (a : R) : f.pol (C a) = f.scheme.π.spCoord a :=
  f.scheme.π.polyRaw_C ..

@[simp] theorem pol_X (j : P.J) : f.pol (X j) = f.coord j :=
  f.scheme.π.polyRaw_X ..

theorem rawMap_poly (p : MvPolynomial P.J R) :
    f.project.rawMap (PSpace.poly p) = f.pol p := by
  rw [PSpace.rawMap_poly, project_fst]
  rfl

theorem pol_self (i : P.I) : f.pol (f i) = 0 := by
  rw [← rawMap_poly]
  exact (PSpace.zeroIdeal_le_ker_iff ..).mp f.ker_ι.ge i

theorem ideal_le_ker : f.ideal ≤ RingHom.ker f.pol :=
  Ideal.span_le.mpr (Set.range_subset_iff.mpr (fun i => f.pol_self i))

theorem reg_pol {p : MvPolynomial P.J R} {d : ℕ} (hp : p.IsHomogeneous d) :
    (f.O1 ^ d).Reg (f.pol p) :=
  f.scheme.π.reg_polyRaw hp f.reg_coord

variable (a : R →+* A) {f' : Eqns P A} (h : f.map a = f')

private theorem cart_snd :
    (f.cart a h).hom ≫ f.project ≫ prod.snd = f'.project ≫ prod.snd :=
  ((PSpace.relCart_comm_iff ..).mp (f.comm_cart a h)).symm

theorem cart_O1 :
    (f.cart a h).hom.lineMap f.O1 = f'.O1 := by
  rw [O1, O1, PSpace.lineMap_relO1, PSpace.lineMap_relO1,
    ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap]
  rw [f.cart_snd a h]

theorem cart_coord (j : P.J) :
    (f.cart a h).hom.rawMap (f.coord j) = f'.coord j := by
  rw [coord, coord, PSpace.rawMap_relX, PSpace.rawMap_relX,
    ← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap]
  rw [f.cart_snd a h]

theorem cart_pol (p : MvPolynomial P.J R) :
    (f.cart a h).hom.rawMap (f.pol p) = f'.pol (MvPolynomial.map a p) := by
  rw [pol, Scheme.Hom.rawMap_polyRaw, pol, Scheme.Hom.polyRaw_map]
  simp_rw [cart_coord, (f.cart a h).over]

def sectionMap (d : ℕ) :
    letI := Module.compHom (f.O1.powMod (d : ℤ)).Sections f.scheme.π.spSections
    homogeneousSubmodule P.J R d →ₗ[R] (f.O1.powMod (d : ℤ)).Sections :=
  letI := Module.compHom (f.O1.powMod (d : ℤ)).Sections f.scheme.π.spSections
  { toFun p := LineBundle.sectionOfReg _ (f.pol p) (by rw [zpow_natCast]; exact f.reg_pol p.2)
    map_add' p q := by
      ext x
      exact congrFun (map_add f.pol p.val q.val) x
    map_smul' c p := by
      ext x
      change f.pol (c • p.val) x = f.scheme.π.spCoord c x * f.pol p.val x
      rw [smul_eq_C_mul, map_mul, pol_C]
      rfl }

lemma sectionMap_apply (d : ℕ) (p) (x u) : f.sectionMap d p x u = f.pol p x := rfl

end Eqns

/-- Adjunction degree. -/
def Format.canDeg (P : Format) : ℤ := (∑ i, (P.d i : ℤ)) - P.M

/-- Cohomology calculation in positive dimension for powers of the
hyperplane bundle. -/
structure Eqns.Cohom {P : Format} {R : Type} [CommRing R] (f : Eqns P R) : Prop where
  sections (d : ℕ) {s : f.scheme.X.Raw} : (f.O1 ^ d).Reg s →
    ∃ p : MvPolynomial P.J R, p.IsHomogeneous d ∧ f.pol p = s
  kernel {d : ℕ} {p : MvPolynomial P.J R} : p.IsHomogeneous d →
    f.pol p = 0 → p ∈ f.ideal
  negative {d : ℤ} {s : f.scheme.X.Raw} : d < 0 → (f.O1 ^ d).Reg s → s = 0
  vanish (d : ℤ) {i : ℤ} : i ≠ 0 → i ≠ P.m → Subsingleton ((f.O1.powMod d).H i)
  duality : f.O1.HasDuality f.scheme.π.spSections P.m P.canDeg

class CICohom : Prop where
  cohom {P : Format} {K : Type} [Field K] [CharZero K]
    {f : Eqns P K} (hm : 0 < P.m) (hg : f.Good) : f.Cohom

namespace Eqns.Cohom

variable {P : Format} {R : Type} [CommRing R] {f : Eqns P R} (h : f.Cohom)
include h

lemma surjective_sectionMap (d : ℕ) : Function.Surjective (f.sectionMap d) := by
  intro s
  have hs := (f.O1 ^ (d : ℤ)).reg_sections s
  let a : f.scheme.X.Raw := fun x => s x ()
  obtain ⟨p,hp,e⟩ := h.sections d (s := a) (by rw [← zpow_natCast]; exact hs)
  exact ⟨⟨p,hp⟩, by ext x; exact congrFun e x⟩

lemma pol_zero_iff {d : ℕ} {p : MvPolynomial P.J R} (hp : p.IsHomogeneous d) :
    f.pol p = 0 ↔ p ∈ f.ideal := ⟨h.kernel hp, fun h => f.ideal_le_ker h⟩

lemma sectionMap_zero_iff (d : ℕ) (p) : f.sectionMap d p = 0 ↔ p.val ∈ f.ideal := by
  rw [← h.pol_zero_iff p.property]
  exact ⟨fun e => funext fun x => congrArg (fun s => s.app x ()) e,
    fun e => by ext x; exact congrFun e x⟩

lemma negative_sections {d : ℤ} (hd : d < 0) : Subsingleton (f.O1.powMod d).Sections := by
  refine ⟨fun a b => ?_⟩
  ext x
  exact congrFun ((h.negative hd ((f.O1 ^ d).reg_sections a)).trans
    (h.negative hd ((f.O1 ^ d).reg_sections b)).symm) x

lemma vanish_top {d : ℤ} (hd : P.canDeg < d) : Subsingleton ((f.O1.powMod d).H P.m) :=
  let ⟨_, ht⟩ := h.duality
  ht.subsingleton (add_sub_cancel ..) (h.negative_sections (by omega))

end Eqns.Cohom

end OAI.NumberTheory.Transcendence.MumfordTate.H.CI
