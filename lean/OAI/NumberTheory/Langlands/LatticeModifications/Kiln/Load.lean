module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Oracle

/-!
# Loading slower badges
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kiln
open Filter Topology Supply Vacuum Dust
open scoped Ac

variable {I : Type} {U : UFrame I} {r : I → RateCard} {S : Shelf} {X Y Z : Badges}

abbrev scale (r : I → RateCard) (X : Badges) (i : I) := (r i).unit X

open Finset

lemma unit_pos (r : RateCard) (X : Badges) : 0 < r.unit X := by
  refine prod_pos fun s _ => ?_
  unfold RateCard.slot
  split
  · obtain ⟨_,h⟩ := ‹Finset.Nonempty _›
    exact (r.pos _).trans_le (le_sup' _ h)
  · exact one_pos

lemma scale_pos (i : I) : 0 < scale r X i := unit_pos _ _

def Rise (U : UFrame I) (S : Shelf) (r : I → RateCard) :=
  ∀ {x y : Badge}, x ∈ S.inventory → y ∈ S.inventory → x.slot = y.slot → S.slower x y →
    Tendsto (fun i => (r i).rate x / (r i).rate y) U.f (𝓝 0)

/-- Load the base word X out to Y, with extra badges lagging. -/
structure Load (S : Shelf) (X Y : Badges) : Prop where
  sub : Y ⊆ S.inventory
  has : X ⊆ Y
  slow : ∀ y ∈ Y, ∃ x ∈ X, y.slot = x.slot ∧ (y = x ∨ S.slower y x)

namespace Load

lemma refl (h : X ⊆ S.inventory) : Load S X X :=
  ⟨h,Subset.refl _,fun _ hy => ⟨_,hy,rfl,.inl rfl⟩⟩

lemma grow (h : Load S X Y) (k : Z ⊆ S.inventory) (q : S.Lags Z X) :
    Load S X (Y ∪ Z) := by
  refine ⟨union_subset h.sub k,h.has.trans subset_union_left,
    forall_mem_union.mpr ⟨h.slow,?_⟩⟩
  intro z hz
  obtain ⟨x,hx,e,y⟩ := q z hz
  exact ⟨x,hx,e,.inr y⟩

lemma one (h : X ⊆ S.inventory) (k : Y ⊆ S.inventory) (q : S.Lags Y X) :
    Load S X (X ∪ Y) := (refl h).grow k q

lemma slots (h : Load S X Y) : Y.slots = X.slots := by
  refine Subset.antisymm ?_ (image_subset_image h.has)
  intro s hs
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hs
  obtain ⟨x,hx,e,_⟩ := h.slow y hy
  exact mem_image.mpr ⟨x,hx,e.symm⟩

lemma unary (h : Load S X Y) {s} (x : S.Unary s X) : S.Unary s Y :=
  ⟨h.sub,x.active,h.slots.trans x.slots⟩

private lemma onSlots {s : ℕ} {x : Badge} :
    x ∈ X.onSlots {s} ↔ x ∈ X ∧ x.slot = s := by simp [Badges.onSlots]

lemma scale_eq (h : Load S X Y) (k : Rise U S r) : scale r Y =ᶠ[U.f] scale r X := by
  have e : ∀ᶠ i in U.f, ∀ y ∈ Y, ∃ x ∈ X, y.slot = x.slot ∧ (r i).rate y ≤ (r i).rate x := by
    refine (eventually_all_finset _).mpr fun y hy => ?_
    obtain ⟨x,hx,g,rfl|w⟩ := h.slow y hy
    · exact .of_forall fun _ => ⟨_,hx,rfl,le_rfl⟩
    exact ((k (h.sub hy) (h.sub (h.has hx)) g w).eventually (ge_mem_nhds one_pos)).mono
      fun i t => ⟨x,hx,g,(div_le_one ((r i).pos _)).mp t⟩
  filter_upwards [e] with i high
  refine prod_congr h.slots ?_
  intro s hs
  have ne : (X.onSlots {s}).Nonempty := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    exact ⟨x,onSlots.mpr ⟨hx,rfl⟩⟩
  have sub : X.onSlots {s} ⊆ Y.onSlots {s} := filter_subset_filter _ h.has
  unfold RateCard.slot
  rw [dite_eq_left (ne.mono sub),dite_eq_left ne]
  refine le_antisymm (sup'_le _ _ fun y hy => ?_) (sup'_mono _ sub _)
  obtain ⟨hy,f⟩ := onSlots.mp hy
  obtain ⟨x,hx,g,v⟩ := high y hy
  exact v.trans (le_sup' _ (onSlots.mpr ⟨hx,g.symm.trans f⟩))

end Load

lemma multi_union (x : S.Multi X) (y : S.Multi Y) : S.Multi (X ∪ Y) :=
  ⟨union_subset x.sub y.sub,x.nonempty,
    by rw [Badges.face,image_union]; exact union_subset x.face y.face,
    by rw [Badges.slots,image_union,← Badges.slots,← Badges.slots,x.slots,y.slots,union_idempotent]⟩

lemma width_union (d : Disjoint X Y) : width (X ∪ Y) = width X + width Y := by
  ext c
  simp [width,Badges.width,sum_union d]

end OAI.NumberTheory.Langlands.LatticeModifications.Kiln
