module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgCoeff
public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgLine
public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgTangent
public import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSSliceSpec

/-!
# Family and orbit results for complete intersections (specification)
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped Matrix

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI

structure Family (P : Format) (K : Type) [Field K] where
  U : SchFT K
  smooth_U : Smooth U.π
  X : SFT U.X
  smooth : Smooth X.π
  proper : IsProper X.π
  ι : X ⟶ PSpace.rel P.J U.X
  closedImmersion : IsClosedImmersion ι.hom
  point {R : Type} [CommRing R] (p : K →+* R) {f : Eqns P R} (hf : f.Good) :
    Sp R ⟶ U.X
  point_over {R : Type} [CommRing R] (p : K →+* R) {f : Eqns P R} (hf : f.Good) :
    point p hf ≫ U.π = Sp.map p
  cart {R : Type} [CommRing R] (p : K →+* R) {f : Eqns P R} (hf : f.Good) :
    SFT.Cart (point p hf) f.scheme X
  comm {R : Type} [CommRing R] (p : K →+* R) {f : Eqns P R} (hf : f.Good) :
    (cart p hf).Comm (PSpace.relCart P.J (point p hf)) f.ι ι
  point_map {R S : Type} [CommRing R] [CommRing S] {p : K →+* R} {p' : K →+* S}
    (a : R →+* S) (hp : a.comp p = p')
    {f : Eqns P R} {f' : Eqns P S} (e : f.map a = f') (hf : f.Good) (hf' : f'.Good) :
    Sp.map a ≫ point p hf = point p' hf'

namespace Family

attribute [instance] smooth_U smooth proper closedImmersion

variable {P : Format} {K : Type} [Field K] (F : Family P K)

theorem cart_map {R S : Type} [CommRing R] [CommRing S] {p : K →+* R} {p' : K →+* S}
    (a : R →+* S) (hp : a.comp p = p')
    {f : Eqns P R} {f' : Eqns P S} (e : f.map a = f') (hf : f.Good) (hf' : f'.Good) :
    (f.cart a e).hom ≫ (F.cart p hf).hom = (F.cart p' hf').hom := by
  rw [← cancel_mono F.ι.hom, Category.assoc]
  rw [← F.comm p hf, ← F.comm p' hf', ← Category.assoc, ← f.comm_cart a e,
    ← F.point_map a hp e hf hf', PSpace.relCart_comp, Category.assoc]
  rfl

theorem point_section {f : Eqns P K} (hf : f.Good) :
    F.point (RingHom.id _) hf ≫ F.U.π = 𝟙 (Sp K) := by
  rw [F.point_over, Sp.map_id]

def pt (f : {f : Eqns P K | f.Good}) : F.U.X.pt K :=
  ⟨F.point (RingHom.id _) f.property⟩

end Family

class FamilySpec : Prop where
  family (P : Format) (K : Type) [Field K] : Nonempty (Family P K)
  arch (P : Format) : ∃ F : Family P ℂ, Continuous F.pt
  paramOpen (P : Format) : VHS.ParamOpen {f : Eqns P ℂ | f.Good}
  isOpen (P : Format) : IsOpen {f : Eqns P ℂ | f.Good}
  isPreconnected (P : Format) : IsPreconnected {f : Eqns P ℂ | f.Good}
  line {P : Format} {f : Eqns P ℂ} (hf : f.Good) (δ : Eqns P ℂ) :
    ∃ A : IVHS.Param, (f.line δ A).Good

open Matrix.GeneralLinearGroup

class OrbitSpec : Prop where
  lift_of_map {P : Format} {K L : Type} [Field K] [Field L]
    {f f' : Eqns P K} {g : GL P.J K} (a : K →+* L) :
    (f.map a).Lift (f'.map a) (map a g) → f.Lift f' g
  motions (P : Format) :
    VHS.Motions {f : Eqns P ℂ | f.Good} Eqns.ProjEquiv Eqns.W
  /-- Nonscalar stabilizers move normal directions. -/
  aut {P : Format} (hm : 0 < P.m) (hr : 0 < P.r) (hP : ¬P.Exceptional)
    {f : Eqns P ℂ} (hf : f.Good) (hl : f.LieScalar)
    {g : GL P.J ℂ} (hg : f.Lift f g)
    (hne : ¬ ∃ a : ℂˣ, g.val = a.val • (1 : Matrix P.J P.J ℂ)) :
    ∃ (d e : Eqns P ℂ) (A : IVHS.Param),
      d - e ∉ f.W ∧ (f.line d A).Good ∧ (f.line e A).Good ∧
      (f.line d A).Lift (f.line e A) (map (algebraMap ℂ A.R) g)

end OAI.NumberTheory.Transcendence.MumfordTate.H.CI
