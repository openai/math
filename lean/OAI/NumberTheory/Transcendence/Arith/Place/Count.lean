module

public import OAI.NumberTheory.Transcendence.Arith.Places
import OAI.NumberTheory.Transcendence.Arith.Place.Value

/-!
# Counting places
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Arith

open NumberField

variable (K : Type*) [Field K] [NumberField K]

def finitePlaces (S : Set Nat.Primes) : Set (Place K) :=
  {v | v.base.elim False (· ∈ S)}

variable {K} {S : Set Nat.Primes}

@[simp] lemma inf_notMem_finitePlaces (v : InfinitePlace K) :
    Place.inf v ∉ finitePlaces K S := id

@[simp] lemma fin_mem_finitePlaces (v : FinPlace K) :
    Place.fin v ∈ finitePlaces K S ↔ v.resPrime ∈ S := Iff.rfl

lemma finitePlaces_finite (h : S.Finite) : (finitePlaces K S).Finite :=
  (places_finite h).subset (by rintro (_|v); simp; exact fun h => h)

variable (K S)

lemma card_places (h : S.Finite) :
    Nat.card (places K S) = Nat.card (InfinitePlace K) + Nat.card (finitePlaces K S) := by
  have : Finite (finitePlaces K S) := finitePlaces_finite h
  rw [← Nat.card_sum]
  symm
  refine Nat.card_congr {
    toFun
      | .inl v => ⟨.inf v, trivial⟩
      | .inr v => ⟨v, by rcases v with ⟨_ | _, hv⟩; trivial; exact hv⟩
    invFun
      | ⟨.inf v,_⟩ => .inl v
      | ⟨.fin v,hv⟩ => .inr ⟨.fin v,hv⟩
    left_inv := ?_
    right_inv := by rintro ⟨_ | _, _⟩ <;> rfl
  }
  rintro (_|⟨_|_,h⟩)
  · rfl
  · exact h.elim
  · rfl

noncomputable def finitePlacesEquiv :
    (Σ q : S, PPlace K q.val) ≃ finitePlaces K S where
  toFun
    | ⟨q,v⟩ => ⟨.fin v.val, (fin_mem_finitePlaces ..).mpr
                 ((show q.val = v.val.resPrime from Subtype.ext v.property.symm) ▸ q.property)⟩
  invFun
    | ⟨.fin v,hv⟩ => ⟨⟨v.resPrime,hv⟩,⟨v,rfl⟩⟩
    | ⟨.inf _,h⟩ => h.elim
  left_inv := by
    rintro ⟨⟨q,_⟩,⟨v,h⟩⟩
    obtain rfl : q = v.resPrime := Subtype.ext h.symm
    rfl
  right_inv := by
    rintro ⟨_ | _,h⟩
    · exact h.elim
    · rfl

lemma card_finitePlaces (T : Finset Nat.Primes) :
    Nat.card (finitePlaces K T) = ∑ q ∈ T, Nat.card (PPlace K q) := by
  rw [← Nat.card_congr (finitePlacesEquiv ..), Nat.card_sigma]
  exact T.sum_attach (fun q => Nat.card (PPlace K q))

end OAI.NumberTheory.Transcendence.Arith
