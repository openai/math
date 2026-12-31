module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tier
public import OAI.NumberTheory.Langlands.LatticeModifications.SupplyBook

/-!
# Projection of poses and zipping words

Projections ignore unused offsets. Thus on a product of two pose spaces
with disjoint slots we can project to *both* factors simultaneously.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}

variable {v : Venue l y} {A B D : Badges}

namespace Venue.Pose

structure Projects (P : v.Pose Z) (Q : v.Pose A.slots) : Prop where
  slots : A.slots ⊆ Z
  pair (k : A.slots) : P.pair ⟨k, slots k.2⟩ = Q.pair k
  offset (b : Badge) (hb : b ∈ A) : P.offset b = Q.offset b

lemma projects_restrict (P : v.Pose Z) (h : A.slots ⊆ Z) :
    P.Projects (P.restrict h) :=
  ⟨h, fun _ => rfl, fun _ _ => rfl⟩

namespace Projects

variable {P : v.Pose Z} {Q : v.Pose A.slots}

lemma self (Q : v.Pose A.slots) : Q.Projects Q :=
  ⟨Finset.Subset.refl _, fun _ => rfl, fun _ _ => rfl⟩

lemma tier (h : P.Projects Q) {n} (hP : P.Tier n) : Q.Tier n :=
  fun k => h.pair k ▸ hP _

lemma inside (h : P.Projects Q) {x m} (hP : P.Inside x m D) (sub : A ⊆ D) :
    Q.Inside x m A :=
  fun b hb => h.offset b hb ▸ hP b (sub hb)

end Projects

end Venue.Pose

lemma CatWords.cover_slots (h : CatWords A B D) : A.slots ∪ B.slots = D.slots := by
  rw [← h.eq]
  exact (Finset.image_union ..).symm

namespace Venue.Pose

variable (h : CatWords A B D) (P : v.Pose A.slots) (Q : v.Pose B.slots)

def zip : v.Pose D.slots where
  pair k :=
    if hk : (k : ℕ) ∈ A.slots then P.pair ⟨_, hk⟩
    else Q.pair ⟨_, (Finset.mem_union.mp (h.cover_slots.ge k.2)).resolve_left hk⟩
  offset b :=
    if b ∈ A then P.offset b else Q.offset b

lemma zip_left : (zip h P Q).Projects P :=
  ⟨Finset.image_subset_image h.left, fun k => dite_eq_left k.2, fun _ hb => ite_eq_left hb⟩

lemma zip_right_of_pair
    (he : ∀ (k) (ha : k ∈ A.slots) (hb : k ∈ B.slots), P.pair ⟨k, ha⟩ = Q.pair ⟨k, hb⟩) :
    (zip h P Q).Projects Q := by
  refine ⟨Finset.image_subset_image h.right, ?_,
    fun _ hb => ite_eq_right (Finset.disjoint_right.mp h.disj hb)⟩
  intro k
  by_cases hk : (k : ℕ) ∈ A.slots
  · exact (zip_left h P Q).pair ⟨_, hk⟩ |>.trans (he _ hk _)
  · exact dite_eq_right hk

lemma zip_right (disj : Disjoint A.slots B.slots) :
    (zip h P Q).Projects Q :=
  zip_right_of_pair h P Q fun _ ha hb => (Finset.disjoint_left.mp disj ha hb).elim

end Venue.Pose

lemma CatWords.allows {r : Station I l y} {i}
    {P : r.poses A i} {Q : r.poses B i} {R : r.poses D i}
    (h : CatWords A B D) (ha : R.Projects P) (hb : R.Projects Q) (n) :
    r.Allows D n i R ↔ r.Allows A n i P ∧ r.Allows B n i Q := by
  constructor
  · intro hd
    exact ⟨⟨ha.tier hd.1, ha.inside hd.2 h.left⟩, ⟨hb.tier hd.1, hb.inside hd.2 h.right⟩⟩
  · rintro ⟨ap, aq⟩
    constructor
    · rintro ⟨k, hk⟩
      rcases Finset.mem_union.mp (h.cover_slots.ge hk) with hx | hx
      · exact (ha.pair ⟨_, hx⟩).symm ▸ ap.1 _
      · exact (hb.pair ⟨_, hx⟩).symm ▸ aq.1 _
    · intro t ht
      rcases Finset.mem_union.mp (h.eq.ge ht) with hx | hx
      · exact (ha.offset t hx).symm ▸ ap.2 _ hx
      · exact (hb.offset t hx).symm ▸ aq.2 _ hx

end OAI.NumberTheory.Langlands.LatticeModifications
