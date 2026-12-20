module

public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

/-! # Places of a number field -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SAV

open NumberField IsDedekindDomain

/-- Places of a number field: infinite places and nonzero primes. -/
inductive Place (K : Type) [Field K] [NumberField K]
  | infinite (v : InfinitePlace K)
  | finite (v : HeightOneSpectrum (𝓞 K))

namespace Place

variable {K : Type} [Field K] [NumberField K]

/-- The completion at a place. -/
def Completion : Place K → Type
  | .infinite v => v.Completion
  | .finite v => v.adicCompletion K

instance (v : Place K) : NormedField v.Completion := match v with
  | .infinite w => inferInstanceAs (NormedField w.Completion)
  | .finite w => inferInstanceAs (NormedField (w.adicCompletion K))

variable {k : Type} [Field k] [Algebra k K]

instance (v : Place K) : Algebra k v.Completion := match v with
  | .infinite w => inferInstanceAs (Algebra k w.Completion)
  | .finite w => inferInstanceAs (Algebra k (w.adicCompletion K))

instance (v : Place K) : IsScalarTower k K v.Completion := match v with
  | .infinite _ => .of_algebraMap_eq fun _ => rfl
  | .finite w => inferInstanceAs (IsScalarTower k K (w.adicCompletion K))

instance (v : Place K) : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

end Place

end SAV
