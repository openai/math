module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SitesReg

/-! # Regular sections as commutative algebras, for the orders API -/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

namespace Reg

variable {k : Type} [CommRing k] {R S T : CommAlgCat.{0} k}

/-- Regular sections on an open, as a `k`-algebra. -/
def O (U : SpecOpen R) : CommAlgCat k :=
  letI := ((algebraMap R (Reg U)).comp (algebraMap k R)).toAlgebra
  CommAlgCat.of k (Reg U)

/-- Inclusion (not necessarily injective) into regular sections. -/
def inc (U : SpecOpen R) : R ⟶ O U :=
  ConcreteCategory.ofHom { algebraMap R (Reg U) with commutes' := fun _ => rfl }


variable {U U' U'' : SpecOpen R} {V V' : SpecOpen S} {W : SpecOpen T}

/-- Forget `k`-algebra structure. -/
def val : O U ≃+* Reg U := RingEquiv.refl _

lemma val_inc (U : SpecOpen R) (x : R) :
    val (inc U x) = algebraMap R (Reg U) x := rfl

/-- Inclusion of scalars, composed with the ambient inclusion. -/
lemma inc_algebraMap (U : SpecOpen R) (c : k) :
    inc U (algebraMap k R c) = algebraMap k (O U) c :=
  (inc U).hom.commutes c

/-- Pullback of sections, bundled in `CommAlgCat`. -/
def pullO (f : R ⟶ S) (h : V ≤ preim f.hom.toRingHom U) : O U ⟶ O V :=
  ConcreteCategory.ofHom {
    Reg.map _ h with
    commutes' := fun c => by
      rw [← inc_algebraMap U, ← inc_algebraMap V]
      change Reg.map _ h (algebraMap R (Reg U) _) = _
      rw [Reg.map_algebraMap]
      exact congrArg (algebraMap S (Reg V)) (f.hom.commutes c) }

/-- Restriction of sections, bundled in `CommAlgCat`. -/
def resO (h : U' ≤ U) : O U ⟶ O U' :=
  ConcreteCategory.ofHom {
    (Reg.res h).toRingHom with
    commutes' := fun c => (Reg.res h).commutes (algebraMap k R c) }

variable (f : R ⟶ S) (g : S ⟶ T)

lemma val_pullO (h : V ≤ preim f.hom.toRingHom U) (x : O U) :
    val (pullO f h x) = Reg.map _ h (val x) := rfl

lemma val_resO (h : U' ≤ U) (x : O U) :
    val (resO h x) = Reg.res h (val x) := rfl

lemma inc_pullO (h : V ≤ preim f.hom.toRingHom U) :
    inc U ≫ pullO f h = f ≫ inc V :=
  CommAlgCat.hom_ext (AlgHom.ext fun x => Reg.map_algebraMap _ h x)

lemma inc_resO (h : U' ≤ U) :
    inc U ≫ resO h = inc U' :=
  CommAlgCat.hom_ext (AlgHom.ext (Reg.res h).commutes)

lemma resO_refl (U : SpecOpen R) : resO (le_refl U) = 𝟙 _ :=
  CommAlgCat.hom_ext (AlgHom.ext fun x => Reg.res_refl_apply (val x))

lemma resO_resO (h : U' ≤ U) (h' : U'' ≤ U') :
    resO h ≫ resO h' = resO (h'.trans h) :=
  CommAlgCat.hom_ext (AlgHom.ext fun x => Reg.res_res h h' x)

lemma pullO_id (h : U' ≤ preim (𝟙 R : R ⟶ R).hom.toRingHom U) :
    pullO (𝟙 R) h = resO (show U' ≤ U from h) :=
  CommAlgCat.hom_ext (AlgHom.ext fun x =>
    DFunLike.congr_fun (Reg.map_id h) x)

lemma pullO_pullO (h : V ≤ preim f.hom.toRingHom U) (h' : W ≤ preim g.hom.toRingHom V) :
    pullO f h ≫ pullO g h' = pullO (f ≫ g) (h'.trans (preim_mono _ h)) :=
  CommAlgCat.hom_ext (AlgHom.ext fun x => Reg.map_map _ _ h h' x)

lemma resO_pullO (h : U' ≤ U) (h' : V ≤ preim f.hom.toRingHom U') :
    resO h ≫ pullO f h' = pullO f (h'.trans (preim_mono _ h)) :=
  CommAlgCat.hom_ext (AlgHom.ext fun x => Reg.map_res _ h h' x)

lemma pullO_resO (h : V ≤ preim f.hom.toRingHom U) (h' : V' ≤ V) :
    pullO f h ≫ resO h' = pullO f (h'.trans h) :=
  CommAlgCat.hom_ext (AlgHom.ext fun x => Reg.res_map _ h h' x)

instance (R : CommAlgCat.{0} k) : IsIso (inc (⊤ : SpecOpen R)) := by
  let b := AlgEquiv.ofBijective (inc (⊤ : SpecOpen R)).hom (by exact Reg.top_bijective)
  let e := CommAlgCat.isoMk b
  change IsIso e.hom
  infer_instance

/-- The affine map lands in U. -/
abbrev Lands (f : R ⟶ S) (U : SpecOpen R) := (⊤ : SpecOpen S) ≤ preim f.hom.toRingHom U

/-- Evaluate sections on an affine whose image lies in the open. -/
def evalO (h : Lands f U) : O U ⟶ S := pullO f h ≫ inv (inc _)

lemma inc_evalO (h : Lands f U) :
    inc U ≫ evalO f h = f := by
  rw [evalO, ← Category.assoc, inc_pullO, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

lemma resO_evalO (h : U' ≤ U) (h' : Lands f U') :
    resO h ≫ evalO f h' = evalO f (h'.trans (preim_mono _ h)) := by
  rw [evalO, ← Category.assoc, resO_pullO, evalO]

lemma pullO_evalO (h : V ≤ preim f.hom.toRingHom U) (h' : Lands g V) :
    pullO f h ≫ evalO g h' = evalO (f ≫ g) (h'.trans (preim_mono _ h)) := by
  rw [evalO, ← Category.assoc, pullO_pullO, evalO]

lemma preim_top (f : R ⟶ S) :
    preim f.hom.toRingHom ⊤ = (⊤ : SpecOpen S) := rfl

lemma lands_top (f : R ⟶ S) : Lands f ⊤ := (preim_top f).ge

lemma evalO_comp (h : Lands f U) :
    evalO f h ≫ g = evalO (f ≫ g) ((lands_top g).trans (preim_mono _ h)) := by
  rw [← pullO_evalO f g h (lands_top g), evalO]
  rw [Category.assoc]
  congr 1
  rw [← cancel_epi (inc (⊤ : SpecOpen S)), inc_evalO, ← Category.assoc,
    IsIso.hom_inv_id, Category.id_comp]

lemma congr_evalO {f g : R ⟶ S} {h : Lands f U} {h' : Lands g U} (e : f = g) :
    evalO f h = evalO g h' := by cases e; rfl

lemma congr_pullO {f g : R ⟶ S} {h : V ≤ preim f.hom.toRingHom U}
    {h' : V ≤ preim g.hom.toRingHom U} (e : f = g) :
    pullO f h = pullO g h' := by cases e; rfl

end Reg

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
