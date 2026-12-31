module

public import OAI.NumberTheory.Langlands.AG.ZMT
public import Mathlib.RingTheory.AdjoinRoot

/-!
# One-equation finite covers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb

open _root_.CategoryTheory AG Space

namespace Bin

open Polynomial Function

variable {k : Type} [CommRing k] {A B C : CommAlgCat.{0} k}

def value (a : A ⟶ B) (t : B) : Polynomial A →+* B := eval₂RingHom a.hom.toRingHom t

lemma map_value (b : B ⟶ C) (a : A ⟶ B) (t : B) (q : Polynomial A) :
    b.hom (value a t q) = value (a ≫ b) (b.hom t) q :=
  hom_eval₂ _ _ b.hom.toRingHom _

abbrev tr (a : A ⟶ B) (q : Polynomial A) : Polynomial B := q.map a.hom.toRingHom

lemma value_tr (a : A ⟶ B) (b : B ⟶ C) (q : Polynomial A) (t : C) :
    value b t (tr a q) = value (a ≫ b) t q := eval₂_map ..

lemma eval_tr (a : A ⟶ B) (q : Polynomial A) (t : B) :
    (tr a q).eval t = value a t q := (eval₂_eq_eval_map ..).symm

def box (p : Polynomial A) : CommAlgCat.{0} k := CommAlgCat.of k (AdjoinRoot p)

variable (p : Polynomial A)

instance : Algebra A (box p) := inferInstanceAs (Algebra A (AdjoinRoot p))
instance : IsScalarTower k A (box p) := inferInstanceAs (IsScalarTower k A (AdjoinRoot p))

def into : A ⟶ box p := CommAlgCat.ofHom (IsScalarTower.toAlgHom k A _)
def seed : box p := AdjoinRoot.root p
def form : Polynomial A →+* box p := value (into p) (seed p)

lemma form_mk (q : Polynomial A) : form p q = AdjoinRoot.mk p q := AdjoinRoot.aeval_eq q

lemma form_zero (q : Polynomial A) : form p q = 0 ↔ p ∣ q := by
  rw [form_mk]; exact AdjoinRoot.mk_eq_zero

lemma form_self : form p p = 0 := (form_zero ..).mpr dvd_rfl

lemma onto : Surjective (form p) := by
  intro x
  obtain ⟨q, h⟩ := AdjoinRoot.mk_surjective (g := p) x
  exact ⟨q, (form_mk ..).trans h⟩

variable {p}

lemma map_form (b : box p ⟶ B) (q : Polynomial A) :
    b.hom (form p q) = value (into p ≫ b) (b.hom (seed p)) q :=
  map_value ..

lemma equation (b : box p ⟶ B) : value (into p ≫ b) (b.hom (seed p)) p = 0 := by
  rw [← map_form, form_self, map_zero]

lemma ext {b c : box p ⟶ B} (h : into p ≫ b = into p ≫ c)
    (e : b.hom (seed p) = c.hom (seed p)) : b = c := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
  obtain ⟨q, rfl⟩ := onto p x
  rw [map_form, map_form, h, e]

def unpack (a : A ⟶ B) (t : B) (h : value a t p = 0) : box p ⟶ B :=
  CommAlgCat.ofHom (AdjoinRoot.liftAlgHom p a.hom t h)

lemma into_unpack (a : A ⟶ B) (t : B) (h : value a t p = 0) :
    into p ≫ unpack a t h = a :=
  CommAlgCat.hom_ext (AlgHom.ext (AdjoinRoot.liftAlgHom_of p a.hom t h))

lemma unpack_seed (a : A ⟶ B) (t : B) (h : value a t p = 0) :
    (unpack a t h).hom (seed p) = t :=
  AdjoinRoot.liftAlgHom_root ..

def changeBox (a : A ⟶ B) (p : Polynomial A) : box p ⟶ box (tr a p) :=
  unpack (a ≫ into _) (seed _) (by rw [← value_tr]; exact form_self _)

lemma into_changeBox (a : A ⟶ B) (p : Polynomial A) :
    into p ≫ changeBox a p = a ≫ into _ := into_unpack ..

lemma changeBox_seed (a : A ⟶ B) (p : Polynomial A) :
    (changeBox a p).hom (seed p) = seed _ := unpack_seed ..

lemma changeBox_pushout (a : A ⟶ B) (p : Polynomial A) :
    IsPushout (into p) a (changeBox a p) (into _) := by
  refine .mk' (into_changeBox ..) (fun T f g h e => ext e ?_) ?_
  · rw [← changeBox_seed]
    exact congrArg (·.hom (seed p)) h
  · intro T b c eq
    have z : value c (b.hom (seed p)) (tr a p) = 0 := by rw [value_tr, ← eq]; exact equation _
    refine ⟨unpack _ _ z,
      ext ?_ ?_, into_unpack ..⟩
    · rw [← Category.assoc, into_changeBox, Category.assoc, into_unpack, eq]
    · change (unpack _ _ z).hom ((changeBox a p).hom _) = _
      rw [changeBox_seed, unpack_seed]

variable {q : Polynomial A}

def trim (h : q ∣ p) : box p ⟶ box q :=
  unpack (into _) (seed _) ((form_zero ..).mpr h)

lemma into_trim (h : q ∣ p) : into p ≫ trim h = into _ := into_unpack ..

lemma trim_seed (h : q ∣ p) : (trim h).hom (seed p) = seed _ := unpack_seed ..

lemma trim_form (h : q ∣ p) (f : Polynomial A) :
    (trim h).hom (form p f) = form q f := by
  rw [map_form, into_trim, trim_seed]
  rfl

lemma trim_surj (h : q ∣ p) : Surjective (trim h).hom := by
  intro x
  obtain ⟨f, rfl⟩ := onto q x
  exact ⟨_, trim_form h f⟩

lemma trim_lift (h : q ∣ p) (b : box p ⟶ B) (hb : b.hom (form p q) = 0) :
    ∃ c, trim h ≫ c = b := by
  rw [map_form] at hb
  refine ⟨unpack _ _ hb, ext ?_ ?_⟩
  · rw [← Category.assoc, into_trim, into_unpack]
  · change (unpack _ _ hb).hom ((trim h).hom _) = _
    rw [trim_seed, unpack_seed]

def basis (mon : p.Monic) : Module.Basis (Fin p.natDegree) A (box p) :=
  (AdjoinRoot.powerBasis' mon).basis

lemma finite (mon : p.Monic) : (into p).hom.toRingHom.Finite :=
  RingHom.finite_algebraMap.mpr (Module.Finite.of_basis (basis mon))

lemma flat (mon : p.Monic) : (into p).hom.toRingHom.Flat :=
  RingHom.flat_algebraMap_iff.mpr (by
    have : Module.Free A (box p) := .of_basis (basis mon)
    exact inferInstanceAs (Module.Flat A (box p)))

end Bin
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb
