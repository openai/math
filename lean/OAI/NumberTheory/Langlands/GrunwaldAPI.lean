module

public import OAI.NumberTheory.Langlands.PlacesGalois
public import OAI.NumberTheory.Langlands.LocalFieldDegree

/-!
# Prime-exponent character approximation

Grunwald–Wang input to reciprocity. We only require prime exponents;
in this case no factor 2 is needed. Also formulate a marker version,
in which one inertia element sees a primitive root of unity and the
conjugate inertia elements from other embeddings see trivial values.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

class GrunwaldAPI : Prop where
  /-- Simultaneous approximation at places by finite order characters. -/
  exists_char {F : Type} [Field F] [NumberField F]
      {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
      (r : Nat.Primes)
      (S : Set (Place F)) (hS : S.Finite)
      (ψ : (v : Place F) → AbsGal v.Comp →* k)
      (hopen : ∀ v ∈ S, IsOpen ((ψ v).ker : Set (AbsGal v.Comp)))
      (hpow : ∀ v ∈ S, (ψ v) ^ r.val = 1) :
      ∃ χ : AbsGal F →* k, IsOpen (χ.ker : Set (AbsGal F)) ∧ χ ^ r.val = 1 ∧
        ∀ v ∈ S, ∀ g, χ (v.loc.galMap g) = ψ v g

  /-- Existential choice of marker, trivial at a prescribed finite set of finite
  places. -/
  exists_marker {F : Type} [Field F] [NumberField F]
      (e : ClosureHom ℚ F) (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
      (r : Nat.Primes)
      (S : Set (FinPlace F)) (hS : S.Finite) :
      ∃ χ : AbsGal F →* k, IsOpen (χ.ker : Set (AbsGal F)) ∧ χ ^ r.val = 1 ∧
        (∀ v ∈ S, ∀ g, χ (v.loc.galMap g) = 1) ∧
        ∃ m : AbsGal F, IsPrimitiveRoot (χ m) r.val ∧
          (∃ v ∉ S, ∃ n ∈ AbsGal.inertia v.Comp, v.loc.galMap n = m) ∧
          ∀ g : AbsGal ℚ, g ∉ Set.range e.galMap →
            ∃ m', e.galMap m' = g⁻¹ * e.galMap m * g ∧ χ m' = 1 ∧
              ∃ v ∉ S, ∃ n ∈ AbsGal.inertia v.Comp, IsConj (v.loc.galMap n) m'

end OAI.NumberTheory.Langlands
