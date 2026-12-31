module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.SongLine

/-!
# Single-slot induction with a tempo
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

open scoped Ac
open Depths

variable {k : ℕ} {N : Plinth r.v k} {a : Badge}

variable {X : Role U r}

lemma Plays.smaller {A B : Badges} (e : Plays A k) (h : B ⊆ A) (ne : B.Nonempty) :
    Plays B k := by
  have sub : B.slots ⊆ {k} := by rw [← e]; exact Finset.image_subset_image h
  exact Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_singleton]
    exact Finset.card_pos.mpr (ne.image _))

lemma Tempo.fast_smaller {A B : Badges} (w : Tempo r U N A a) (h : B ⊆ A)
    (mem : a ∈ B) :
    r.Fast U B k a :=
  ⟨Badges.mem_atSlot.mpr ⟨mem, (Badges.mem_atSlot.mp w.fast.1).2⟩, fun b hb =>
    w.fast.2 b (by
      rw [Badges.mem_atSlot] at hb ⊢
      exact ⟨h hb.1, hb.2⟩)⟩

/-- On a single slot, keeping fastest preserves cube separation. -/
lemma Tempo.valid_smaller {B : Badges} (w : Tempo r U N X.A a) (h : B ⊆ X.A)
    (e : Plays B k) (mem : a ∈ B) :
    r.Valid U B := by
  refine X.valid.restrict h ⟨?_⟩
  intro z f fast b hb ne
  have hz : z ∈ B.slots := Station.Fast.slot (r := r) fast
  rw [e, Finset.mem_singleton] at hz
  subst z
  have hf := fast.unique (w.fast_smaller h mem)
  subst f
  refine X.valid.flight.royal.ratio w.fast ?_ ne
  rw [Badges.mem_atSlot] at hb ⊢
  exact ⟨h hb.1, hb.2⟩

lemma Tempo.smaller {A B : Badges} (w : Tempo r U N A a) (h : B ⊆ A)
    (v : r.Valid U B) (mem : a ∈ B) :
    Tempo r U N B a where
  fast := w.fast_smaller h mem
  accept := w.accept
  walk := w.walk
  flight := v.flight

lemma snip (blank : X.t = []) (e : Plays X.A k) (w : Tempo r U N X.A a)
    (no : X.A ≠ {a}) :
    ∃ s : Cleave X, s.Plus k a ∧
      Tempo r U N s.left.A a ∧ s.left.A.card < X.A.card ∧ ∃ j, s.right.A = {j} := by
  obtain ⟨j, hj, ne⟩ : ∃ j ∈ X.A, j ≠ a := by
    by_contra! hh
    exact no (Finset.Subset.antisymm (fun j hj => by simp [hh j hj])
      (Finset.singleton_subset_iff.mpr w.mem))
  have sub := Finset.erase_subset j X.A
  have mem := Finset.mem_erase.mpr ⟨ne.symm, w.mem⟩
  have ex := e.smaller sub ⟨_, mem⟩
  let s : Cleave X := {
    west := X.A.erase j
    east := {j}
    cat := ⟨by simp, by rw [Finset.union_comm]; simpa using Finset.insert_erase hj⟩
    validWest := w.valid_smaller (X := X) sub ex mem
    validEast := X.valid.singleton hj
    first := fun h => (h blank).elim
  }
  have g : s.Plus k a :=
    ⟨e, ex, e.smaller s.cat.right (Finset.singleton_nonempty _),
      show a ∉ ({j} : Badges) from by simpa using ne.symm⟩
  have w' := w.smaller s.cat.left s.left.valid mem
  exact ⟨s, g, w', Finset.card_erase_lt_of_mem hj, j, rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
