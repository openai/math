module

public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
import OAI.NumberTheory.Transcendence.Arith.Place.Value

/-! Places over a set of primes. -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Arith

variable (K : Type*) [Field K] [NumberField K] {L : Type*} [Field L] [NumberField L]

/-- Places over S and infinity. -/
def places (S : Set Nat.Primes) : Set (Place K) :=
  {v | v.base.elim True (· ∈ S)}

variable {K} {S : Set Nat.Primes}

@[simp] lemma inf_mem_places (v : NumberField.InfinitePlace K) :
    Place.inf v ∈ places K S := trivial

@[simp] lemma fin_mem_places (v : FinPlace K) :
    Place.fin v ∈ places K S ↔ v.resPrime ∈ S := Iff.rfl

lemma Place.IsInf.mem_places {v : Place K} (hv : v.IsInf) : v ∈ places K S := by
  cases v <;> simp_all

@[simp] lemma comap_mem_places (f : K →+* L) (w : Place L) :
    w.comap f ∈ places K S ↔ w ∈ places L S := by simp [places]

lemma places_mono : Monotone (places K) := by
  rintro _ _ h (_|_) <;> simp
  exact fun hv ↦ h hv

lemma places_finite (h : S.Finite) : (places K S).Finite := by
  refine ((Place.finite_base K none).union
    (h.biUnion fun p _ ↦ Place.finite_base K (some p))).subset ?_
  rintro (_|v) hv
  · exact Or.inl rfl
  · exact Or.inr (Set.mem_biUnion hv rfl)

end OAI.NumberTheory.Transcendence.Arith
