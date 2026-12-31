module

public import OAI.NumberTheory.Langlands.AdeleBasic
public import Mathlib.Analysis.Complex.Circle

/-!
Character prescription, Grunwald-Wang with single exponent bound (`lem:g-characters`).
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Parting

/-- For any finite set of places (here indexed by `ι`) and continuous circle characters there
of order dividing m, a Hecke character of order dividing 2m with those local components exists. -/
@[expose] public def Characters : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {m : ℕ}, 0 < m →
    ∀ {ι : Type} [Finite ι] (v : ι → Place F), Function.Injective v →
      ∀ ψ : (i : ι) → (v i).Compˣ →ₜ* Circle, (∀ i x, ψ i x ^ m = 1) →
        ∃ χ : IdeleClass F →ₜ* Circle, (∀ c, χ c ^ (2 * m) = 1) ∧
          ∀ i x, χ (IdeleClass.single (v i) x) = ψ i x

end OAI.NumberTheory.Langlands.GaloisReciprocity.Parting
