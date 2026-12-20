module
public import OAI.NumberTheory.RankCircuits.LT.Finite.Pad
public import OAI.NumberTheory.RankCircuits.LT.Match.Post

/-! Indexing good keys. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology
open scoped Classical

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {S : Set Nat.Primes}

structure Key (K : Type) [Field K] [NumberField K] (S : Set Nat.Primes) where
  p : Nat.Primes
  mem : p ∈ S
  v : Spot K (some p)

namespace Key

abbrev loc (j : Key K S) := j.v.place

variable (j : Key K S)

lemma loc_inj : Function.Injective (loc : Key K S → Place K) := by
  rintro ⟨p,h,v⟩ ⟨q,h',w⟩ e
  cases e
  rfl

lemma sep {j k : Key K S} (h : j ≠ k) :
    Disjoint ({j.loc} : Set _) {k.loc} :=
  Set.disjoint_singleton.mpr (loc_inj.ne h)

lemma arch (v : Spot K none) : Disjoint ({v.place} : Set _) {j.loc} :=
  Set.disjoint_singleton.mpr (fun h => by cases h)

lemma bad : Disjoint (badPlaces K S) {j.loc} :=
  Set.disjoint_right.mpr (by
    rintro _ rfl ⟨p,hp,e⟩
    exact hp ((Option.some.inj e) ▸ j.mem))

def away (j : Key K S) : Set (Place K) := {j.loc}ᶜ

lemma sub_away {s : Set (Place K)} (h : Disjoint s {j.loc}) : s ⊆ j.away :=
  Set.subset_compl_iff_disjoint_right.mpr h

lemma disjoint_away : Disjoint ({j.loc} : Set _) j.away := disjoint_compl_right

def under (f : K →+* E) (j : Key E S) : Key K S := ⟨j.p,j.mem,j.v.under f⟩

lemma under_surj (f : K →+* E) : Function.Surjective (under f (S:=S)) := by
  rintro ⟨p,h,v⟩
  obtain ⟨w,rfl⟩ := Spot.under_surjective f v
  exact ⟨⟨p,h,w⟩, rfl⟩

end Key

def finPlaces (K : Type) [Field K] [NumberField K] : Set (Place K) :=
  {v | v.row ≠ none}

lemma fin_arch (v : Spot K none) : Disjoint (finPlaces K) {v.place} :=
  Set.disjoint_right.mpr (by rintro _ rfl h; exact h rfl)

lemma fin_key (j : Key K S) : {j.loc} ⊆ finPlaces K :=
  Set.singleton_subset_iff.mpr (fun e => by cases e)

lemma fin_bad : badPlaces K S ⊆ finPlaces K := by
  rintro v ⟨_,_,e⟩ h
  rw [h] at e
  cases e

lemma fin_cases (S : Set Nat.Primes) {u : Place K} (h : u ∈ finPlaces K) :
    u ∈ badPlaces K S ∨ ∃ j : Key K S, j.loc = u := by
  rcases u with ⟨_|p,v⟩
  · exact (h rfl).elim
  by_cases hp : p ∈ S
  · exact .inr ⟨⟨p,hp,v⟩,rfl⟩
  · exact .inl ⟨p,hp,rfl⟩

end OAI.NumberTheory.RankCircuits.LT.Match
