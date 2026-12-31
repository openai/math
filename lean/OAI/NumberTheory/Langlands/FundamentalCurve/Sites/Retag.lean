module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Aff

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory


/-- A change of base name. Its action on affines keeps the ring definitionally. Warning: Algebra instance
ambiguity if writing both algebra structures with `k=l` and nonidentity retagging in
the same expression. -/
structure Retag (k l : Type) [CommRing k] [CommRing l] where
  equiv : k ≃+* l
  alg (S : Aff k) : Algebra l S.unop
  align (S : Aff k) (c : k) :
    @algebraMap l S.unop _ _ (alg S) (equiv c) = algebraMap k S.unop c

namespace Retag

variable {k l m : Type} [CommRing k] [CommRing l] [CommRing m] {S T U : Aff k}

def ofEquiv (p : k ≃+* l) : Retag k l where
  equiv := p
  alg S := ((algebraMap k S.unop).comp p.symm.toRingHom).toAlgebra
  align S c := by
    change algebraMap k S.unop (p.symm (p c)) = _
    rw [p.symm_apply_apply]

abbrev refl (k : Type) [CommRing k] : Retag k k where
  equiv := .refl _
  alg _ := inferInstance
  align _ _ := rfl

@[ext] theorem ext {e e' : Retag k l} (h : e.equiv = e'.equiv) : e = e' := by
  obtain ⟨p,a,ha⟩ := e
  obtain ⟨q,b,hb⟩ := e'
  change p = q at h
  subst q
  have he : a = b := by
    funext S
    apply Algebra.algebra_ext
    intro c
    obtain ⟨_,rfl⟩ := p.surjective c
    rw [ha,hb]
  subst b
  rfl

variable (e : Retag k l)

abbrev obj (S : Aff k) : Aff l :=
  Opposite.op (@CommAlgCat.of _ _ _ _ (e.alg S))

theorem algebraMap_eq (S : Aff k) (c : k) :
    algebraMap l (e.obj S).unop (e.equiv c) = algebraMap k S.unop c :=
  e.align S c

def symm : Retag l k := ofEquiv e.equiv.symm

abbrev trans (e' : Retag l m) : Retag k m where
  equiv := e.equiv.trans e'.equiv
  alg S := e'.alg (e.obj S)
  align S c := (e'.align (e.obj S) _).trans (e.align S c)

@[simp] theorem symm_trans : e.symm.trans e = refl _ :=
  ext (RingEquiv.ext e.equiv.apply_symm_apply)

@[simp] theorem trans_symm : e.trans e.symm = refl _ :=
  ext (RingEquiv.ext e.equiv.symm_apply_apply)

@[simp] theorem symm_symm : e.symm.symm = e := ext rfl

@[simp] theorem refl_obj (S : Aff k) : (refl k).obj S = S := rfl
theorem trans_obj (e' : Retag l m) (S : Aff k) :
    (e.trans e').obj S = e'.obj (e.obj S) := rfl

@[simp] theorem symm_obj_obj (S : Aff k) : e.symm.obj (e.obj S) = S := by
  rw [← trans_obj, trans_symm, refl_obj]

@[simp] theorem obj_symm_obj (S : Aff l) : e.obj (e.symm.obj S) = S := by
  rw [← trans_obj, symm_trans, refl_obj]

theorem obj_bijective : Function.Bijective e.obj :=
  ⟨Function.LeftInverse.injective e.symm_obj_obj,
    Function.RightInverse.surjective e.obj_symm_obj⟩

def map (f : S ⟶ T) : e.obj S ⟶ e.obj T :=
  (CommAlgCat.ofHom (X := (e.obj T).unop) (Y := (e.obj S).unop)
    { f.unop.hom.toRingHom with
      commutes' := by
        intro c
        obtain ⟨c,rfl⟩ := e.equiv.surjective c
        rw [e.algebraMap_eq, e.algebraMap_eq]
        exact f.unop.hom.commutes c }).op

def pull (g : e.obj S ⟶ e.obj T) : S ⟶ T :=
  (CommAlgCat.ofHom
    { g.unop.hom.toRingHom with
      commutes' := by
        intro c
        change g.unop.hom (algebraMap k T.unop c) = _
        rw [← e.algebraMap_eq T, g.unop.hom.commutes, e.algebraMap_eq] }).op

@[simp] theorem pull_map (f : S ⟶ T) : e.pull (e.map f) = f := rfl

@[simp] theorem map_pull (g : e.obj S ⟶ e.obj T) : e.map (e.pull g) = g := rfl

theorem map_bijective : Function.Bijective (e.map (S := S) (T := T)) :=
  ⟨Function.LeftInverse.injective e.pull_map, Function.RightInverse.surjective e.map_pull⟩

@[simp] theorem map_id (S : Aff k) : e.map (𝟙 S) = 𝟙 _ := rfl

@[simp] theorem map_comp (f : S ⟶ T) (g : T ⟶ U) :
    e.map (f ≫ g) = e.map f ≫ e.map g := rfl

theorem refl_map (f : S ⟶ T) : (refl k).map f = f := rfl

theorem trans_map (e' : Retag l m) (f : S ⟶ T) :
    (e.trans e').map f = e'.map (e.map f) := rfl

def functor : Aff k ⥤ Aff l where
  obj := e.obj
  map := e.map

instance : e.functor.IsEquivalence where
  faithful := ⟨fun h => e.map_bijective.injective h⟩
  full := ⟨e.map_bijective.surjective⟩
  essSurj := ⟨by rintro S; obtain ⟨T,rfl⟩ := e.obj_bijective.surjective S; exact ⟨T, ⟨Iso.refl _⟩⟩⟩

end Retag
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
