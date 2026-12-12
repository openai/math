module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel.PointExcision
import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# Quiet models

Assume we are testing generation: vanishing is membership in a thick
subcategory containing the pre-ball relations. More generally we take
a vanishing predicate satisfying certain rules (Hush). Call a model
quiet if every smooth extension vanishes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel.Generation

open CategoryTheory Cell LocalMotives Function

variable {R : Type} [CommRing R] {p : ℕ}

structure Hush (R : Type) [CommRing R] (p : ℕ) where
  Kill : PolynomialModel R p → Prop
  null {D : PolynomialModel R p} : Null D → Kill D
  cut_iff {D : PolynomialModel R p} {x y : D.A} (s : Cut D x y) :
    Kill s.F → Kill s.M → (Kill s.L ↔ Kill D)
  excise_iff {D E : PolynomialModel R p} {x : D.A}
    (hx : ∀ (Z : PolynomialModel R p) (z : Z ⟶ D), z.rh.Smooth → IsUnit (z.rh x) → Kill Z)
    (f : E ⟶ D) (et : f.rh.Etale)
    (e : ∀ {T : Type} [CommRing T], ∀ a : D.A →+* T, a x = 0 →
      ∃! b : E.A →+* T, b.comp f.rh = a) :
    Kill E ↔ Kill D

namespace Hush

variable (H : Hush R p)
  {D E F G : PolynomialModel R p}

def Quiet (D : PolynomialModel R p) : Prop :=
  ∀ (E : PolynomialModel R p) (f : E ⟶ D), f.rh.Smooth → H.Kill E

def Hushed (D : PolynomialModel R p) (x : D.A) : Prop :=
  ∀ (E : PolynomialModel R p) (f : E ⟶ D), f.rh.Smooth → IsUnit (f.rh x) → H.Kill E

lemma extend {N : Cell (PolynomialModel R p) → Prop} (null : ∀ A, Rel A → V.Null N A)
    {A} : V.Null Rel A → V.Null N A := by
  apply Thick.closure_le
  intro B h
  cases h with
  | of h => exact null _ h
  | rat C n hn => exact Thick.of (.rat C n hn)

lemma square_iff {N : Cell (PolynomialModel R p) → Prop} {i : F ⟶ D} {j : G ⟶ E}
    (m : pair j ⟶ pair i) (h : V.Null N (cone m))
    (hf : V.Null N (single F)) (hg : V.Null N (single G)) :
    V.Null N (single E) ↔ V.Null N (single D) := by
  have w : V.Null N (pair j) ↔ V.Null N (pair i) :=
    ⟨fun a => (Thick.cone_iff_of_source m a).mp h,
     fun b => (Thick.cone_iff_of_target m b).mp h⟩
  exact (Thick.cone_iff_of_source (singleMap j) hg).symm.trans
    (w.trans (Thick.cone_iff_of_source (singleMap i) hf))

lemma et_sm {A B : Type} [CommRing A] [CommRing B] {f : A →+* B} (e : f.Etale) : f.Smooth :=
  ((RingHom.etale_iff_formallyUnramified_and_smooth _).mp e).2

lemma et_tr {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    {f : A →+* B} {g : B →+* C} (e : f.Etale) (e' : g.Etale) :
    (g.comp f).Etale := RingHom.Etale.stableUnderComposition f g e e'

def ofRel (N : Cell (PolynomialModel R p) → Prop) (ground : Ground R p)
    (hrel : ∀ A, Rel A → V.Null N A) (post : PostRelations) : Hush R p where
  Kill D := V.Null N (single D)
  null h := hrel _ (.null h)
  cut_iff s := square_iff s.map (hrel _ (.cut s))
  excise_iff {D E x} hx f et e := by
    have i := open_jaway D x
    have j := open_jaway E (f.rh x)
    obtain ⟨g,pb⟩ := i.pb f j
    have w := post.excise ground pb.w (fun P =>
      P.excises_etale i j pb.w et fun _ => e)
    exact square_iff _ (extend hrel w)
      (hx _ _ (et_sm i.etale) i.unit)
      (hx _ (E.jaway (f.rh x) ≫ f) (et_sm (et_tr et j.etale)) j.unit)

variable {H}

lemma Quiet.kill (h : H.Quiet D) : H.Kill D :=
  h _ (𝟙 _) (RingHom.Smooth.id _)

lemma Quiet.pull (h : H.Quiet D) (f : E ⟶ D) (sm : f.rh.Smooth) :
    H.Quiet E := fun _ g hg => h _ (g ≫ f) (sm.comp hg)

lemma Hushed.pull {x : D.A} (h : H.Hushed D x) (f : E ⟶ D) (sm : f.rh.Smooth) :
    H.Hushed E (f.rh x) := fun _ g hg => h _ (g ≫ f) (sm.comp hg)

variable (H)

/-! Zariski descent. -/

private def quietIdeal (D : PolynomialModel R p) : Ideal D.A where
  carrier := {x | ∀ (E : PolynomialModel R p) (f : E ⟶ D), f.rh.Etale → IsUnit (f.rh x) → H.Kill E}
  zero_mem' E f _ u := by
    rw [map_zero] at u
    have : IsUnit (p : E.A) := isUnit_of_dvd_unit (dvd_zero _) u
    exact H.null this
  smul_mem' a x hx E f hf u := by
    rw [smul_eq_mul,map_mul,IsUnit.mul_iff] at u
    exact hx E f hf u.2
  add_mem' {x y} hx hy E f hf u := by
    rw [map_add] at u
    obtain ⟨a,ha⟩ := isUnit_iff_exists_inv.mp u
    have c : IsCoprime (f.rh x) (f.rh y) :=
      ⟨a,a, by rw [← mul_add,mul_comm,ha]⟩
    obtain ⟨s⟩ := exists_cut (GC.of_coprime c)
    have l := et_tr hf (s.lopen c).etale
    have r := et_tr hf (s.ropen c).etale
    exact (H.cut_iff s (hy _ (s.r ≫ f) r (s.ropen c).unit)
      (hx _ (s.i ≫ s.l ≫ f) (et_tr l s.il.etale) ((s.lopen c).unit.map s.i.rh))).mp
      (hx _ (s.l ≫ f) l (s.lopen c).unit)

open MvPolynomial

lemma c_smooth (ι : Type) [Finite ι] (A : Type) [CommRing A] :
    (C : A →+* MvPolynomial ι A).Smooth :=
  RingHom.smooth_algebraMap.mpr ⟨inferInstance,inferInstance⟩

@[implicit_reducible] def space (D : PolynomialModel R p) (n : ℕ) : PolynomialModel R p :=
  over D (MvPolynomial (Fin n) D.A) (GS.of_smooth (c_smooth _ _))

@[implicit_reducible] def proj (D : PolynomialModel R p) (n : ℕ) : space D n ⟶ D :=
  hom (IsScalarTower.toAlgHom R D.A (MvPolynomial (Fin n) D.A))

lemma proj_smooth (D : PolynomialModel R p) (n : ℕ) : (proj D n).rh.Smooth := c_smooth _ _

lemma quiet_of_etale (he : ∀ (n : ℕ) (E : PolynomialModel R p) (f : E ⟶ space D n), f.rh.Etale → H.Kill E) :
    H.Quiet D := by
  intro E f sm
  suffices h : H.quietIdeal E = ⊤ from
    (show (1:E.A) ∈ H.quietIdeal E by rw [h]; trivial)
      E (𝟙 _) (RingHom.Etale.of_bijective bijective_id) isUnit_one
  by_contra h
  obtain ⟨m,max,le⟩ := Ideal.exists_le_maximal _ h
  let := f.rh.toAlgebra
  have : Algebra.Smooth D.A E.A := sm
  obtain ⟨x,hx,n,alg,tow,et⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := D.A) (p := m)
  let q := lifted (proj D n) (E.jaway x ≫ f)
    (algebraMap (MvPolynomial (Fin n) D.A) (Localization.Away x)) (by

      exact (IsScalarTower.algebraMap_eq D.A (MvPolynomial (Fin n) D.A)
        (Localization.Away x)).symm.trans
        (IsScalarTower.algebraMap_eq D.A E.A (Localization.Away x)))
  have eq : q.rh.Etale := by
    change (algebraMap (MvPolynomial (Fin n) D.A) (Localization.Away x)).Etale
    exact RingHom.etale_algebraMap.mpr inferInstance
  apply hx (le (show x ∈ H.quietIdeal E from ?_))
  intro F g eg u
  obtain ⟨i,pb⟩ := (open_jaway E x).pb g (j := 𝟙 F) (Open.of_unit u)
  exact he n F (i ≫ q) (et_tr eq (pb.flip.etale eg))

end Hush

/-! Package models from ring maps. -/

/-- Canonical choice of algebra (via toAlgebra). -/
@[implicit_reducible] def model {A : Type} [CommRing A]
    (f : R →+* A) (fp : f.FinitePresentation) (gs : GS p f) : PolynomialModel R p :=
  letI := f.toAlgebra
  haveI : Algebra.FinitePresentation R A := fp
  mkGS A gs

@[implicit_reducible] def nextRock {B : Type} [CommRing B] (D : PolynomialModel R p)
    (f : D.A →+* B) (sm : f.Smooth) : PolynomialModel R p :=
  model (f.comp (algebraMap R D.A))
    (sm.finitePresentation.comp (RingHom.finitePresentation_algebraMap.mpr inferInstance))
    (D.gs.trans (GS.of_smooth sm))

@[implicit_reducible] def nextMap {B : Type} [CommRing B] (D : PolynomialModel R p)
    (f : D.A →+* B) (sm : f.Smooth) : nextRock D f sm ⟶ D :=
  hom ⟨f, fun _ => rfl⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel.Generation
