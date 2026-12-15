module

public import OAI.NumberTheory.Transcendence.Arith.Place.Padic

/-!
Fixed embedding at a finite place, abbreviating `PPlace.embedding`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.Arith

scoped instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

namespace FinPlace

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)

def embedding : K →+* PadicAlgCl v.resPrime.val :=
  PPlace.embedding ⟨v, rfl⟩

@[simp] lemma norm_embedding (x : K) : ‖v.embedding x‖ = v.abv x :=
  PPlace.norm_embedding (p := v.resPrime.val) ⟨v, rfl⟩ x

end FinPlace
end OAI.NumberTheory.Transcendence.Arith
