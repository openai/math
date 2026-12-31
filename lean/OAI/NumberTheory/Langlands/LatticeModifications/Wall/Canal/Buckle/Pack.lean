module

public import OAI.NumberTheory.Langlands.AG.Space.AlgPoint
public import OAI.NumberTheory.Langlands.AG.SheafBasic
public import OAI.NumberTheory.Langlands.AG.SpaceScheme
public import OAI.NumberTheory.Langlands.AG.SpaceBase

/-!
# Packing rational points and testing after field extension
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Buckle

open Langlands

open Langlands.AG Space

variable (p : ℕ) {k : Type} [Field k]

lemma pack [PerfectRing k p] {X : Space k} (h : IsAffine X) :
    ∃ (A : CommAlgCat.{0} k) (_ : PerfectRing A p) (x : X A),
      ∀ y : X (baseAlg k), ∃ f : A ⟶ baseAlg k, X.map f x = y := by
  obtain ⟨B, ⟨e⟩⟩ := h
  let A := CommAlgCat.of k (X (baseAlg k) → k)
  let x : B ⟶ A := CommAlgCat.ofHom (AlgHom.pi fun y => (e.inv.app y).hom)
  refine ⟨A, ?_, e.hom.app x, fun y => ?_⟩
  · change PerfectRing (_ → _) p
    constructor
    have pf := PerfectRing.bijective_frobenius (R := k) (p := p)
    constructor
    · intro _ _ h; exact funext fun i => pf.1 (congrFun h i)
    · intro z
      choose a ha using fun i => pf.2 (z i)
      exact ⟨a, funext ha⟩
  · let f : A ⟶ baseAlg k := CommAlgCat.ofHom (Pi.evalAlgHom k _ y)
    refine ⟨f, ?_⟩
    erw [← e.hom.naturality]
    change e.hom.app (x ≫ f) = y
    exact hom_inv_app e y

lemma extend [Fact p.Prime] [ZeroCast k p] {A B : CommAlgCat.{0} k} {φ : A ⟶ B}
    (hs : Function.Surjective (primeMap φ)) (u : A ⟶ baseAlg k) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : PerfectRing K p)
      (g : B ⟶ CommAlgCat.of k K), φ ≫ g = u ≫ fromBase _ := by
  obtain ⟨q, e⟩ := hs (primeMap u ⊥)
  obtain ⟨r, _, _⟩ := (IsPushout.of_hasPushout φ u).exists_prime e
  obtain ⟨K, _, _, _, _, _, v, -⟩ := pointAlgPerfect p
    (point (X := Spec (pushout φ u)) (𝟙 _) r)
  exact ⟨K, inferInstance, inferInstance, inferInstance, pushout.inl _ _ ≫ v,
    by erw [pushout.condition_assoc]; congr 1; exact (fromBase_unique ..).symm⟩

lemma base_test (X : Space k) [FpqcSheaf X] (B : CommAlgCat.{0} k) [Nontrivial B] :
    Function.Injective (X.map (fromBase B)) := by
  intro x y e
  apply FpqcSheaf.eq
  suffices h : (fromBase B).hom.toRingHom.Flat from
    ⟨⟨Unit, fun _ => B, fun _ => fromBase B, fun _ => h,
        fun _ => ⟨(), Classical.ofNonempty, Subsingleton.elim ..⟩⟩,
      fun _ _ _ => by dsimp only; rw [Space.map_comp, Space.map_comp, e]⟩
  exact RingHom.flat_algebraMap_iff.mpr (inferInstanceAs (Module.Flat k B))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Buckle
