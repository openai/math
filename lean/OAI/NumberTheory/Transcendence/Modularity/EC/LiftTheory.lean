module

public import OAI.NumberTheory.Transcendence.Modularity.EC.Multiplication

/-!
# Interface: lifting homomorphisms

Internal assembly node.
-/

@[expose] public section

open Function

namespace OAI.NumberTheory.Transcendence.Modularity.EC

class LiftTheory : Prop where
  extend_dvr {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
      [Field K] [Algebra R K] [IsFractionRing R K] (E F : EC R) :
    Surjective (fun f : E.Hom F => f.map (algebraMap R K))
  lift_nil {R S : Type} [CommRing R] [CommRing S]
      (i : R →+* S) (hi : Surjective i) (n s : ℕ) (hn : (n : S) = 0)
      (hs : RingHom.ker i ^ (s + 1) = ⊥)
      (E F : EC R) (φ : (E.map i).Hom (F.map i)) :
    ∃ f : E.Hom F, f.map i = n ^ s • φ
  divisible_nil {R S : Type} [CommRing R] [IsLocalRing R] [CommRing S]
      (i : R →+* S) (hi : Surjective i) (hk : IsNilpotent (RingHom.ker i))
      {E F : EC R} (f : E.Hom F) {n : ℕ} (hu : IsUnit (n : R))
      (φ : (E.map i).Hom (F.map i)) (h : f.map i = n • φ) :
    ∃ g : E.Hom F, g.map i = φ ∧ n • g = f
  iso_of_torsion {R S : Type} [CommRing R] [IsLocalRing R] [CommRing S]
      (i : R →+* S) (hi : Surjective i) (hk : RingHom.ker i ^ 2 = ⊥)
      {n : ℕ} (hn : (n : S) = 0) (hn' : n ≠ 0)
      (E F : EC R) (he : F.map i = E.map i)
      (lift_torsion : ∀ {T : Type} [CommRing T] (j : R →+* T)
        (P : (E.map j).Pt), n • P = 0 →
          ∃ Q : (F.map j).Pt, n • Q = 0 ∧
            (Q.map (Ideal.Quotient.mk ((RingHom.ker i).map j))).val =
            (P.map (Ideal.Quotient.mk ((RingHom.ker i).map j))).val) :
    ∃ σ : E.Iso F, σ.mapTo i rfl he = Iso.refl _

end OAI.NumberTheory.Transcendence.Modularity.EC
