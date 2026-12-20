module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel.Basic
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Affinoids.EtaleSite

/-!
# Analytic realization of PolynomialModel charts

For a finite type R-algebra A, its tube here means the affinoid
of generic points with all functions of A bounded by 1. I.e.
generic fiber of the formal model with coordinate algebra
obtained by (weak) completion. We use the direct functor-of-points
definition `IsTube`, and give its affinoid construction.

* `IsTube.presentation`: the standard quotient of a ball.
* `tube`: functor PolynomialModel → Sm.
* `enter`: universal map.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Affinoids

open TateAlgebra CategoryTheory

variable {s : Flavor} {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {R : Type} [CommRing R] {p : ℕ}

/-- Coefficients from a model over R. -/
structure Base (R : Type) [CommRing R] (p : ℕ) (K : Type) [NontriviallyNormedField K] where
  j : R →+* K
  bound (x : R) : ‖j x‖ ≤ 1
  pos : 0 < ‖(p : K)‖
  lt : ‖(p : K)‖ < 1

/-- Dense model of the coefficient integers. -/
structure Base.Good (b : Base R p K) : Prop where
  approx (x : K) (hx : ‖x‖ ≤ 1) (ε : ℝ) (hε : 0 < ε) : ∃ y, ‖b.j y - x‖ ≤ ε
  dvd {x y : R} : ‖b.j x‖ ≤ ‖b.j y‖ → y ∣ x

namespace Space

abbrev Hom.rh {X Y : Space s K} (f : X ⟶ Y) : Y.A →+* X.A := f.algh.toRingHom

lemma rh_comp {X Y Z : Space s K} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).rh = f.rh.comp g.rh := rfl

end Space

variable {b : Base R p K} {X Y T : Space s K}
  {A C : Type} [CommRing A] [CommRing C] [Algebra R A] [Algebra R C]

def Base.map (b : Base R p K) (X : Space s K) : R →+* X.A :=
  (algebraMap K X.A).comp b.j

lemma Base.nat (b : Base R p K) (f : X ⟶ Y) : f.rh.comp (b.map Y) = b.map X :=
  RingHom.ext (fun _ => f.algh.commutes _)

lemma Base.unit (b : Base R p K) (X : Space s K) : IsUnit (p : X.A) :=
  PolynomialModel.unit_map (algebraMap K X.A) (isUnit_iff_ne_zero.mpr (norm_pos_iff.mp b.pos))

def Base.mapPlus (b : Base R p K) (X : Space s K) : R →+* X.plus :=
  (b.map X).codRestrict _ fun x => X.plus_scalar (b.bound x)

/-- Bounded map over R. -/
structure Bdd (b : Base R p K) (a : A →+* X.A) : Prop where
  comm : a.comp (algebraMap R A) = b.map X
  mem (x : A) : a x ∈ X.plus

namespace Bdd

variable {a : A →+* X.A}

lemma base (b : Base R p K) (X : Space s K) : Bdd b (b.map X) :=
  ⟨rfl, fun x => X.plus_scalar (b.bound x)⟩

lemma map (h : Bdd b a) (f : Y ⟶ X) : Bdd b (f.rh.comp a) :=
  ⟨by rw [RingHom.comp_assoc, h.comm, b.nat], fun x => f.mem_plus (h.mem x)⟩

lemma comp_alg (f : C →ₐ[R] A) :
    f.toRingHom.comp (algebraMap R C) = algebraMap R A :=
  f.comp_algebraMap

lemma comp (h : Bdd b a) (f : C →ₐ[R] A) : Bdd b (a.comp f.toRingHom) :=
  ⟨by rw [RingHom.comp_assoc, comp_alg f, h.comm], fun x => h.mem (f x)⟩

lemma comm_of_comp (f : C →ₐ[R] A) (h : Bdd b (a.comp f.toRingHom)) :
    a.comp (algebraMap R A) = b.map X := by
  rw [← comp_alg f, ← RingHom.comp_assoc, h.comm]

lemma of_surj (f : C →ₐ[R] A) (hf : Function.Surjective f) (h : Bdd b (a.comp f.toRingHom)) :
    Bdd b a where
  comm := comm_of_comp f h
  mem x := by obtain ⟨y, rfl⟩ := hf x; exact h.mem y

def plus (h : Bdd b a) : A →+* X.plus :=
  a.codRestrict _ h.mem

lemma plus_comm (h : Bdd b a) : h.plus.comp (algebraMap R A) = b.mapPlus X :=
  RingHom.ext (fun x => Subtype.ext (DFunLike.congr_fun h.comm x))

lemma of_plus {a : A →+* X.plus} (h : a.comp (algebraMap R A) = b.mapPlus X) :
    Bdd b (X.plus.subtype.comp a) :=
  ⟨by rw [RingHom.comp_assoc, h];rfl, fun x => (a x).property⟩

end Bdd

/-- Universal bounded model map: X is the affinoid tube. -/
structure IsTube (b : Base R p K) (a : A →+* X.A) : Prop extends Bdd b a where
  ext {T : Space s K} {f g : T ⟶ X} : f.rh.comp a = g.rh.comp a → f = g
  lift {T : Space s K} (r : A →+* T.A) : Bdd b r → ∃ f : T ⟶ X, f.rh.comp a = r

namespace IsTube

variable {a : A →+* X.A}

lemma iso (h : IsTube b a) {c : A →+* Y.A} (k : IsTube b c)
    (f : X ⟶ Y) (e : f.rh.comp c = a) : IsIso f := by
  obtain ⟨g, d⟩ := h.lift _ k.toBdd
  exact ⟨g, h.ext (by rw [Space.rh_comp, RingHom.comp_assoc, d, e];rfl),
    k.ext (by rw [Space.rh_comp, RingHom.comp_assoc, e, d];rfl)⟩

lemma lift_plus (h : IsTube b a) (r : A →+* T.plus)
    (e : r.comp (algebraMap R A) = b.mapPlus T) :
    ∃ f : T ⟶ X, f.plus.comp h.toBdd.plus = r := by
  obtain ⟨f, g⟩ := h.lift _ (.of_plus e)
  exact ⟨f, RingHom.ext fun x => Subtype.ext (DFunLike.congr_fun g x)⟩

lemma quotient (h : IsTube b a) (f : A →ₐ[R] C) (hf : Function.Surjective f) :
    let I := (RingHom.ker f).map a
    ∃ c : C →+* (X.closed I).A, c.comp f.toRingHom = (X.immersion I).rh.comp a ∧ IsTube b c := by
  intro I
  let i := X.immersion I
  have le := (Space.immersion_ker I).ge
  rw [Ideal.map_le_iff_le_comap] at le
  have e := f.toRingHom.liftOfSurjective_comp hf ⟨i.rh.comp a, le⟩
  generalize f.toRingHom.liftOfSurjective hf ⟨i.rh.comp a, le⟩ = c at e
  change c.comp f.toRingHom = i.rh.comp a at e
  refine ⟨c, e, .of_surj f hf (by rw [e];exact h.toBdd.map i), ?_, ?_⟩
  · intro T g k eq
    rw [← cancel_mono i]
    apply h.ext
    rw [Space.rh_comp, Space.rh_comp, RingHom.comp_assoc, RingHom.comp_assoc,
      ← e, ← RingHom.comp_assoc, eq, RingHom.comp_assoc]
  intro T r hr
  obtain ⟨g, hg⟩ := h.lift _ (hr.comp f)
  obtain ⟨l, hl⟩ := Space.lifts_immersion I g (by
    rw [Ideal.map_le_iff_le_comap]
    change RingHom.ker f ≤ RingHom.ker (g.rh.comp a)
    rw [hg]
    intro x hx
    rw [RingHom.mem_ker, RingHom.comp_apply, show f.toRingHom x = 0 from hx, map_zero])
  refine ⟨l, (RingHom.cancel_right (f := f.toRingHom) hf).mp ?_⟩
  rw [RingHom.comp_assoc, e, ← RingHom.comp_assoc, ← Space.rh_comp, hl, hg]

lemma quotient_map (h : IsTube b a) {c : C →+* Y.A} (k : IsTube b c)
    (f : A →ₐ[R] C) (hf : Function.Surjective f) :
    ∃ i : Y ⟶ X, i.rh.comp a = c.comp f.toRingHom ∧ Space.Closed i ∧
      RingHom.ker i.algh = (RingHom.ker f).map a := by
  obtain ⟨d, e, l⟩ := h.quotient f hf
  obtain ⟨g, hg⟩ := l.lift _ k.toBdd
  have := k.iso l g hg
  have bg := Space.bijective_of_iso g
  refine ⟨g ≫ X.immersion _, ?_, Space.Closed.comp bg.2 (Space.closed_immersion _), ?_⟩
  · rw [Space.rh_comp, RingHom.comp_assoc, ← e, ← RingHom.comp_assoc, hg]
  refine Eq.trans ?_ (Space.immersion_ker _)
  ext x
  rw [RingHom.mem_ker, RingHom.mem_ker, Space.comp_algh, AlgHom.comp_apply,
    map_eq_zero_iff g.algh bg.1]

lemma smooth (h : IsTube b a) (sm : PolynomialModel.GS p (algebraMap R A)) : X.Smooth := by
  intro U V i surj sq f
  have bd := h.toBdd.map f
  let e := RingHom.quotientKerEquivOfSurjective (f := i.rh) surj
  obtain ⟨r, hr, er⟩ := sm (b.unit V) (RingHom.ker i.rh) sq (b.map V)
    (e.symm.toRingHom.comp (f.rh.comp a)) (by
      rw [RingHom.comp_assoc, bd.comm, ← b.nat i]
      exact RingHom.ext fun x => e.injective
        ((RingHom.quotientKerEquivOfSurjective_apply_mk _ _).trans (e.apply_symm_apply _).symm))
  have eq : i.rh.comp r = f.rh.comp a := RingHom.ext fun x =>
    (RingHom.quotientKerEquivOfSurjective_apply_mk (f := i.rh) surj (r x)).symm.trans
      ((congrArg e (DFunLike.congr_fun er x)).trans (e.apply_symm_apply _))
  obtain ⟨g, hg⟩ := h.lift r ⟨hr, fun x => (show Space.Thick i from ⟨surj, sq⟩).plus.mp
    (show (i.rh.comp r) x ∈ U.plus by rw [eq];exact bd.mem x)⟩
  exact ⟨g, h.ext (by rw [Space.rh_comp, RingHom.comp_assoc, hg, eq])⟩

end IsTube

variable [CompleteSpace K]

namespace Space

open MvPolynomial
variable (s) (b : Base R p K) (ι : Type) [Finite ι]

def poly : MvPolynomial ι R →+* (ball s K ι).A :=
  (ball s K ι).plus.subtype.comp (eval₂Hom (b.mapPlus _) (coord s K))

lemma poly_bdd : Bdd b (poly s b ι) :=
  .of_plus (RingHom.ext (eval₂Hom_C _ _))

variable {ι}

lemma poly_X (i : ι) : poly s b ι (MvPolynomial.X i) = coord s K i :=
  congrArg Subtype.val (eval₂Hom_X' ..)

lemma poly_C (r : R) :
    poly s b ι (MvPolynomial.C r) = algebraMap _ _ (b.j r) :=
  DFunLike.congr_fun (poly_bdd s b ι).comm r

variable (ι) [IsAlgClosed K]

lemma poly_tube : IsTube b (poly s b ι) where
  toBdd := poly_bdd ..
  ext {T f g} e := by
    refine ball_ext fun i => Subtype.ext ?_
    change f.rh (coord s K i) = g.rh (coord s K i)
    rw [← poly_X s b i]
    exact DFunLike.congr_fun e _
  lift {T} r h := by
    obtain ⟨f, hf⟩ := exists_toBall (s := s) (fun i => h.plus (MvPolynomial.X i))
    have hf' := ((poly_bdd s b ι).map f).comm.trans h.comm.symm
    exact ⟨f, ringHom_ext (DFunLike.congr_fun hf') fun i => by
      rw [RingHom.comp_apply, poly_X]
      exact congrArg Subtype.val (hf i)⟩

end Space

variable [IsAlgClosed K]

lemma IsTube.presentation {a : A →+* X.A} (h : IsTube b a)
    {ι : Type} [Finite ι] (f : MvPolynomial ι R →ₐ[R] A) (hf : Function.Surjective f) :
    ∃ i : X ⟶ Space.ball s K ι,
      i.rh.comp (Space.poly s b ι) = a.comp f.toRingHom ∧ Space.Closed i ∧
      RingHom.ker i.algh = (RingHom.ker f).map (Space.poly s b ι) :=
  (Space.poly_tube ..).quotient_map h f hf

lemma tube_exists (s : Flavor) (b : Base R p K) (A : Type) [CommRing A] [Algebra R A]
    [h : Algebra.FiniteType R A] :
    ∃ (X : Space s K) (a : A →+* X.A), IsTube b a := by
  obtain ⟨_, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp h
  obtain ⟨_, _, ha⟩ := (Space.poly_tube s b _).quotient f hf
  exact ⟨_, _, ha⟩

variable {D E : PolynomialModel R p}

namespace Tube

variable (s) (b : Base R p K)

lemma exists_obj (D : PolynomialModel R p) : ∃ (X : Sm s K) (a : D.A →+* X.A), IsTube b a := by
  obtain ⟨X, a, h⟩ := tube_exists s b D.A
  exact ⟨⟨X, h.smooth D.gs⟩, a, h⟩

def obj (D : PolynomialModel R p) : Sm s K := (exists_obj s b D).choose
def inc (D : PolynomialModel R p) : D.A →+* (obj s b D).A := (exists_obj s b D).choose_spec.choose
lemma spec (D : PolynomialModel R p) : IsTube b (inc s b D) := (exists_obj s b D).choose_spec.choose_spec

lemma exists_map (f : D ⟶ E) : ∃ g : obj s b D ⟶ obj s b E,
    g.under.rh.comp (inc s b E) = (inc s b D).comp f.rh := by
  obtain ⟨g, hg⟩ := (spec s b E).lift _ ((spec s b D).toBdd.comp f.algh)
  exact ⟨⟨g⟩, hg⟩

def map (f : D ⟶ E) : obj s b D ⟶ obj s b E := (exists_map s b f).choose

lemma map_inc (f : D ⟶ E) :
    (map s b f).under.rh.comp (inc s b E) = (inc s b D).comp f.rh :=
  (exists_map s b f).choose_spec

end Tube

variable (s) (b : Base R p K)

/-- Tube functor. -/
def tube : PolynomialModel R p ⥤ Sm s K where
  obj := Tube.obj s b
  map := Tube.map s b
  map_id D := Sm.under_ext ((Tube.spec s b D).ext ((Tube.map_inc ..).trans (by rfl)))
  map_comp {D E F} f g := by
    apply Sm.under_ext
    apply (Tube.spec s b F).ext
    rw [Sm.comp_under, Space.rh_comp, RingHom.comp_assoc, Tube.map_inc, Tube.map_inc,
      ← RingHom.comp_assoc g.rh, Tube.map_inc]
    rfl

/-- Universal map to the tube algebra. -/
def enter (D : PolynomialModel R p) : D.A →+* ((tube s b).obj D).A := Tube.inc s b D

lemma isTube (D : PolynomialModel R p) : IsTube b (enter s b D) := Tube.spec ..

lemma tube_map (f : D ⟶ E) :
    ((tube s b).map f).under.rh.comp (enter s b E) = (enter s b D).comp f.rh :=
  Tube.map_inc ..

lemma tube_map_apply (f : D ⟶ E) (x : E.A) :
    ((tube s b).map f).under.algh (enter s b E x) = enter s b D (f.algh x) :=
  DFunLike.congr_fun (tube_map ..) _

def enterPlus (D : PolynomialModel R p) : D.A →+* ((tube s b).obj D).plus :=
  (isTube s b D).toBdd.plus

lemma enterPlus_comm (D : PolynomialModel R p) :
    (enterPlus s b D).comp (algebraMap R D.A) = b.mapPlus _ :=
  (isTube ..).toBdd.plus_comm

lemma tube_mapPlus (f : D ⟶ E) :
    ((tube s b).map f).under.plus.comp (enterPlus s b E) = (enterPlus s b D).comp f.rh :=
  RingHom.ext (fun x => Subtype.ext (tube_map_apply s b f x))

namespace Tube

variable {s} {b : Base R p K} {S U : Sm s K}

def coord (f : S ⟶ (tube s b).obj D) : D.A →+* S.plus :=
  f.under.plus.comp (enterPlus s b D)

lemma coord_comm (f : S ⟶ (tube s b).obj D) :
    (coord f).comp (algebraMap R D.A) = b.mapPlus _ :=
  ((isTube s b D).toBdd.map f.under).plus_comm

lemma coord_ext {f g : S ⟶ (tube s b).obj D} (h : coord f = coord g) : f = g :=
  Sm.under_ext ((isTube ..).ext (RingHom.ext (fun x =>
    congrArg Subtype.val (DFunLike.congr_fun h x))))

@[simp] lemma coord_id : coord (𝟙 ((tube s b).obj D)) = enterPlus s b D := rfl

lemma coord_comp (g : U ⟶ S) (f : S ⟶ (tube s b).obj D) :
    coord (g ≫ f) = g.under.plus.comp (coord f) := rfl

@[simp] lemma coord_comp_map (f : S ⟶ (tube s b).obj D) (g : D ⟶ E) :
    coord (f ≫ (tube s b).map g) = (coord f).comp g.rh := by
  rw [coord_comp, coord, tube_mapPlus]
  rfl

lemma coord_lift (a : D.A →+* S.plus) (h : a.comp (algebraMap R D.A) = b.mapPlus _) :
    ∃ f : S ⟶ (tube s b).obj D, coord f = a := by
  obtain ⟨f, hf⟩ := (isTube s b D).lift_plus a h
  exact ⟨⟨f⟩, hf⟩

lemma lift_over (f : D ⟶ E) (g : S ⟶ (tube s b).obj E)
    (a : D.A →+* S.plus) (h : a.comp f.rh = coord g) :
    ∃ l : S ⟶ (tube s b).obj D, l ≫ (tube s b).map f = g ∧ coord l = a := by
  have comm : f.rh.comp (algebraMap R E.A) = algebraMap R D.A := f.algh.comp_algebraMap
  obtain ⟨l, hl⟩ := coord_lift (b := b) a (by rw [← comm, ← RingHom.comp_assoc, h, coord_comm])
  exact ⟨l, coord_ext (by rw [coord_comp_map, hl, h]), hl⟩

variable (s b)

lemma pull {F G : PolynomialModel R p} {i : D ⟶ E} {j : D ⟶ F} {f : E ⟶ G} {g : F ⟶ G}
    (h : PolynomialModel.RSq f.rh g.rh i.rh j.rh) :
    IsPullback ((tube s b).map i) ((tube s b).map j) ((tube s b).map f) ((tube s b).map g) := by
  apply IsPullback.mk'
  · rw [← Functor.map_comp, ← Functor.map_comp, show i ≫ f = j ≫ g from PolynomialModel.hom_ext_ring h.sq]
  · intro _ _ _ a b
    apply coord_ext
    apply h.uniq <;> rw [← coord_comp_map, ← coord_comp_map] <;> congr 1
  intro U l m e
  obtain ⟨a, ai, aj⟩ := h.lift (coord l) (coord m) (by rw [← coord_comp_map, ← coord_comp_map, e])
  obtain ⟨k, ki, hk⟩ := lift_over i l a ai
  exact ⟨k, ki, coord_ext (by rw [coord_comp_map, hk, aj])⟩

open MonoidalCategory CartesianMonoidalCategory

lemma unit_coord (f : S ⟶ (tube s b).obj (𝟙_ _)) :
    coord f = b.mapPlus _ := coord_comm f

lemma unit_ext (f g : S ⟶ (tube s b).obj (𝟙_ _)) : f = g :=
  coord_ext ((unit_coord ..).trans (unit_coord ..).symm)

lemma terminal : IsIso (terminalComparison (tube s b)) := by
  obtain ⟨f, -⟩ := coord_lift (D := 𝟙_ (PolynomialModel R p)) (S := 𝟙_ (Sm s K)) (b := b) (b.mapPlus _) rfl
  exact ⟨f, unit_ext .., Subsingleton.elim ..⟩

lemma prod (D E : PolynomialModel R p) : IsIso (prodComparison (tube s b) D E) := by
  let u (D : PolynomialModel R p) : D ⟶ 𝟙_ _ := ⟨Algebra.ofId R D.A⟩
  have P := pull s b (i := fst D E) (j := snd D E) (f := u D) (g := u E) (PolynomialModel.RSq.tensor R D.A E.A)
  refine ⟨P.lift (fst _ _) (snd _ _) (unit_ext ..), P.hom_ext ?_ ?_, hom_ext _ _ ?_ ?_⟩
  · rw [Category.assoc, P.lift_fst, prodComparison_fst, Category.id_comp]
  · rw [Category.assoc, P.lift_snd, prodComparison_snd, Category.id_comp]
  · rw [Category.assoc, prodComparison_fst, P.lift_fst, Category.id_comp]
  · rw [Category.assoc, prodComparison_snd, P.lift_snd, Category.id_comp]

open Limits

-- As LocalMotives.Sm.pull
instance : (tube s b).Braided :=
  have := terminal s b
  have := prod s b
  have := CartesianMonoidalCategory.preservesLimitsOfShape_discrete_walkingPair_of_isIso_prodComparison (tube s b)
  have := CartesianMonoidalCategory.preservesLimit_empty_of_isIso_terminalComparison (tube s b)
  have := preservesLimitsOfShape_pempty_of_preservesTerminal (tube s b)
  have := PreservesFiniteProducts.of_preserves_binary_and_terminal (tube s b)
  .ofChosenFiniteProducts _

end Tube

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Affinoids
