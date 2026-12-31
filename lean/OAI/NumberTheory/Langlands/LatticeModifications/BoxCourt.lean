module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tier

/-!
# Compact constraints for a pressure assay

These constraints don't refer to the schedule or speed parameters, and
so can be passed transparently from one station to another.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open MGL Filter
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type*}

namespace Venue

structure Court (v : Venue l y) (A : Badges) (n : ℕ) (P : v.Pose A.slots) : Prop where
  bound (k s) : ((P.pair k).string s).Bounded n
  level (b : Badge) (hb : b ∈ A) :
    (Offset.adel (P.offset b))⁻¹ • P.label ⟨b.slot, Finset.mem_image_of_mem _ hb⟩ ∈ S.levels n

lemma Court.mono {v : Venue l y} {A n m} {P : v.Pose A.slots}
    (h : v.Court A n P) (hn : n ≤ m) :
    v.Court A m P :=
  ⟨fun _ _ => (h.bound ..).weaken (by exact_mod_cast hn),
    fun _ hb => S.levels.subset hn (h.level _ hb)⟩

end Venue

abbrev Station.Court (r : Station I l y) (A : Badges) (n : ℕ) (i : I) :=
  (r.v i).Court A n

end OAI.NumberTheory.Langlands.LatticeModifications
