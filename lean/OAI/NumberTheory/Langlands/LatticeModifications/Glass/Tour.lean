module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Yoke

/-!
# Tour induction by slots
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

namespace Yoke

variable {X : Role U r}

def away (A : Badges) (k : ℕ) : Badges := A.filter fun b => b.slot ≠ k

lemma left_slots (A : Badges) (k : ℕ) (hk : k ∈ A.slots) :
    (A.atSlot k).slots = {k} := by
  ext i
  rw [Finset.mem_singleton, Badges.slots, Finset.mem_image]
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact (Badges.mem_atSlot.mp hb).2
  · rintro rfl
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk
    exact ⟨b, Badges.mem_atSlot.mpr ⟨hb, rfl⟩, rfl⟩

def visit (X : Role U r) (e : X.A.slots = Z) (k : ℕ) (hk : k ∈ Z)
    (h : X.t ≠ [] → X.d.slot = k) : Yoke X Z where
  c := {
    west := X.A.atSlot k
    east := away X.A k
    validWest := X.valid_slice (· ∈ ({k} : Finset ℕ))
    validEast := X.valid_slice (· ≠ k)
    cat := {
      disj := Finset.disjoint_left.mpr fun _ hw he =>
        (Finset.mem_filter.mp he).2 (Badges.mem_atSlot.mp hw).2
      eq := by
        ext b
        rw [Finset.mem_union, Badges.mem_atSlot, away, Finset.mem_filter]
        tauto
    }
    first := fun hn => by rw [h hn, left_slots _ _ (e.ge hk)]; simp
  }
  L := {k}
  R := Z.erase k
  west := left_slots _ _ (e.ge hk)
  east := by
    change (away X.A k).slots = _
    rw [← e]
    ext i
    rw [Finset.mem_erase]
    constructor
    · intro a
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp a
      exact ⟨(Finset.mem_filter.mp hb).2, Finset.mem_image_of_mem _ (Finset.mem_filter.mp hb).1⟩
    · rintro ⟨ne, hm⟩
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hb, ne⟩)
  eq := by rw [Finset.singleton_union, Finset.insert_erase hk]
  dis := by simp

end Yoke

theorem tour (P : Role U r → Finset ℕ → Prop)
    (empty : ∀ X : Role U r, X.A.slots = ∅ → P X ∅)
    (single : ∀ (X : Role U r) k, X.A.slots = {k} → P X {k})
    (step : ∀ (X : Role U r) Z (s : Yoke X Z), P s.c.left s.L → P s.c.right s.R → P X Z)
    (X : Role U r) (e : X.A.slots = Z) :
    P X Z := by
  induction Z using Finset.strongInductionOn generalizing X with
  | _ Z ih =>
    rcases Z.eq_empty_or_nonempty with rfl|hn
    · exact empty X e
    have : ∃ k ∈ Z, X.t ≠ [] → X.d.slot = k := by
      cases ht : X.t with
      | nil => obtain ⟨k,hk⟩ := hn; exact ⟨k, hk, fun h => (h rfl).elim⟩
      | cons n _ => exact ⟨_, e.le n.2, fun _ => rfl⟩
    obtain ⟨k, hk, h⟩ := this
    by_cases hz : Z = {k}
    · rw [hz]
      exact single _ _ (e.trans hz)
    let s := Yoke.visit X e k hk h
    exact step X Z s (single _ k s.west) (ih _ (Finset.erase_ssubset hk) _ s.east)

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
