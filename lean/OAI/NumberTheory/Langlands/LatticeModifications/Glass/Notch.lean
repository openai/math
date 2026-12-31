module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Yoke

/-!
# Splitting at one slot taking tape with it
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}

namespace Role

variable (X : Role U r)

def first (k : ℕ) (ht : X.t ≠ [] → k = X.d.slot) : Cleave X where
  west := X.A.filter fun b => b.slot = k
  east := X.A.filter fun b => ¬ b.slot = k
  validWest := X.valid_slice (· = k)
  validEast := X.valid_slice (fun j => ¬ j = k)
  cat := ⟨Finset.disjoint_filter_filter_not _ _ _, Finset.filter_union_filter_not_eq _ _⟩
  first hn := by
    obtain ⟨a, _⟩ := List.exists_mem_of_ne_nil _ hn
    obtain ⟨b, hb, e⟩ := Finset.mem_image.mp a.2
    exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, e.trans (ht hn).symm⟩, e⟩

def start (hz : X.A.slots = Z) (k : ℕ) (hk : k ∈ Z)
    (ht : X.t ≠ [] → k = X.d.slot) : Yoke X Z where
  L := {k}
  R := Z.erase k
  c := X.first k ht
  west := by
    ext j
    rw [Badges.slots, Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨b, h, rfl⟩
      exact (Finset.mem_filter.mp h).2
    · rintro rfl
      obtain ⟨b, hb, h⟩ := Finset.mem_image.mp (hz.ge hk)
      exact ⟨b, Finset.mem_filter.mpr ⟨hb, h⟩, h⟩
  east := by
    ext j
    rw [Badges.slots, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨b, h, rfl⟩
      obtain ⟨hb, e⟩ := Finset.mem_filter.mp h
      exact ⟨e, hz.le (Finset.mem_image_of_mem _ hb)⟩
    · rintro ⟨e, hj⟩
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (hz.ge hj)
      exact ⟨b, Finset.mem_filter.mpr ⟨hb, e⟩, rfl⟩
  eq := by rw [Finset.singleton_union, Finset.insert_erase hk]
  dis := by simp

lemma first_exists (hz : X.A.slots = Z) (hne : Z.Nonempty) :
    ∃ k ∈ Z, X.t ≠ [] → k = X.d.slot := by
  by_cases hn : X.t = []
  · exact hne.imp fun _ hk => ⟨hk, fun h => (h hn).elim⟩
  obtain ⟨a, _⟩ := List.exists_mem_of_ne_nil _ hn
  exact ⟨_, hz.le a.2, fun _ => rfl⟩

end Role


/-- Reduce a stall argument to empty, singleton and composition. -/
lemma stall_induction
    {goal : ∀ {Z : Finset ℕ} (_ : Role U r) (_ : Stand r.v Z), Prop}
    (empty : ∀ (X : Role U r) (N : Stand r.v ∅), X.Stall N → goal X N)
    (single : ∀ (k : ℕ) (X : Role U r) (N : Stand r.v {k}), X.Stall N → goal X N)
    (step : ∀ {Z} (X : Role U r) (N : Stand r.v Z), X.Stall N → ∀ s : Yoke X Z,
      goal s.c.left (s.left N) → goal s.c.right (s.right N) → goal X N)
    (X : Role U r) (N : Stand r.v Z) (h : X.Stall N) : goal X N := by
  induction Z using Finset.strongInductionOn generalizing X with
  | _ Z ih =>
    rcases Z.eq_empty_or_nonempty with rfl | hne
    · exact empty X N h
    obtain ⟨k, hk, ht⟩ := X.first_exists h.slots hne
    let s := X.start h.slots k hk ht
    exact step X N h s (single k _ _ (s.stall_left h))
      (ih s.R (Finset.erase_ssubset hk) _ _ (s.stall_right h))

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
