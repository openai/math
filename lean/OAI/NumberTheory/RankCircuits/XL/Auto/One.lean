module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Components

/-!
# A single component
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


lemma Level.FullDet.cover_one {L : Level} (h : L.FullDet) :
    Cover L (fun _ : Unit => 1) :=
  fun g => by
    obtain ⟨x,k,m,e⟩ := h.factor g
    exact ⟨(),x,k,m,by rwa [mul_one]⟩

namespace Sect

variable {X : Type*} [MulAction QG X] {L : Level}

/-- Stabilizer condition on a would-be value at 1. -/
def OneFixed (L : Level) (x : X) : Prop :=
  ∀ γ, sgK γ ∈ L.ka → sgQ γ • x = x

lemma oneFixed_iff_rat (x : X) :
    OneFixed L x ↔ ∀ γ, irat γ ∈ L.ga → γ • x = x := by
  constructor
  · intro h γ m
    obtain ⟨δ,rfl⟩ := Level.exists_sgQ m
    apply h
    rwa [irat_sgQ,Level.ig_mem_ga] at m
  · intro h γ m
    exact h _ (by rwa [irat_sgQ,Level.ig_mem_ga])

lemma oneFixed {s : Sect X} (h : Fixed L s) : OneFixed L (s 1) :=
  (oneFixed_iff_rat _).mpr fun γ m => h.stabilizer _ γ (by simpa)

lemma ext_one (d : L.FullDet) {s t : Sect X}
    (hs : Fixed L s) (ht : Fixed L t) (e : s 1 = t 1) : s = t :=
  d.cover_one.ext hs ht (fun _ => e)

lemma exists_one (d : L.FullDet) {x : X} (h : OneFixed L x) :
    ∃ s : Sect X, Fixed L s ∧ s 1 = x := by
  obtain ⟨s,f,e⟩ := d.cover_one.exists_sect d.toGood (fun _ => x)
    (fun _ _ γ m => (oneFixed_iff_rat _).mp h γ (by simpa using m))
  exact ⟨s,f,e ()⟩

def ofOne (d : L.FullDet) (x : X) (h : OneFixed L x) : Sect X :=
  (exists_one d h).choose

lemma fixed_ofOne (d : L.FullDet) (x : X) (h : OneFixed L x) :
    Fixed L (ofOne d x h) := (exists_one d h).choose_spec.1

@[simp] lemma ofOne_one (d : L.FullDet) (x : X) (h : OneFixed L x) :
    ofOne d x h 1 = x := (exists_one d h).choose_spec.2

lemma fixed_larger (d : L.FullDet) {M : Level} (d' : M.FullDet)
    (m : L ≤ M) {s : Sect X} (h : Fixed L s) :
    Fixed M s ↔ OneFixed M (s 1) := by
  refine ⟨oneFixed, fun t => ?_⟩
  obtain ⟨u,f,e⟩ := exists_one d' t
  rwa [← ext_one d (f.mono m) h e]

end Sect

end OAI.NumberTheory.RankCircuits.XL.Auto
