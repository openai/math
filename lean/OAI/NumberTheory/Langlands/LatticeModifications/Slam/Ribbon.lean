module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slam.Event

/-!
# Ribbon: a thin left inventory
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slam

set_option autoImplicit false

open Filter
open scoped _root_.Topology

open Filigree Clearance Anchor Supply Stereo
open ArithmeticShtukas Choreo

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {s : Slate S} {g : Rise l Unit}

structure Ribbon (s : Slate S) where
  G : Face
  sub : G ⊆ s.G 0
  pin : (s.hub 0).val ∈ G

abbrev Slate.broad (s : Slate S) : Ribbon s := ⟨_, le_rfl, (s.hub 0).property⟩

abbrev Slate.narrow (s : Slate S) : Ribbon s :=
  ⟨{(s.hub 0).val}, Finset.singleton_subset_iff.mpr (s.hub 0).property, Finset.mem_singleton_self _⟩

namespace Ribbon

variable (r : Ribbon s)

abbrev hub : r.G := ⟨_, r.pin⟩

abbrev pair : Twin := { s.pair with fx := r.G }

lemma slots {a q} (h : Polished s a q) : r.G.slots = {0} := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · rw [← h.slots 0]
    exact Finset.image_subset_image r.sub
  · rw [Finset.card_singleton]
    exact Finset.card_pos.mpr (Finset.Nonempty.image ⟨_, r.pin⟩ _)

lemma good {a q} (h : Polished s a q) : r.pair.Good :=
  ⟨h.pair.1, r.slots h, h.pair.right⟩

lemma region : r.pair.face ⊆ s.pair.face :=
  Finset.union_subset_union r.sub le_rfl

end Ribbon

namespace Event

variable (e : Event s g) (r : Ribbon s)

abbrev film : Tune l (g.y ()) :=
  { e.θ with pair := r.pair, left := r.hub }

end Event

end OAI.NumberTheory.Langlands.LatticeModifications.Slam
