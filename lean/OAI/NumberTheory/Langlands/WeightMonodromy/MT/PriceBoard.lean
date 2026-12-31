module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Price

/-!
# Finite boards in MT

Ordered by inclusion; any object using only paid variables is supported
by all sufficiently large boards. Restrict boards to an allocation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open EN Set

open Filter

lemma Paid.keys_ne {A} (x : Paid A) : x.keys.Nonempty := by
  induction x with
  | leaf => rw [keys]; exact singleton_nonempty _
  | @frag _ _ n _ _ _ hn ih =>
    rw [keys]
    exact (ih ⟨0,Nat.pos_of_ne_zero hn⟩).mono (subset_iUnion _ _)

lemma Paid.keys_of_parent {A} {x : Paid A} {p : Item} (hp : p ∈ x.parents) :
    p.2.keys ⊆ x.keys := by
  cases x with
  | leaf => rw [parents] at hp; cases hp
  | frag =>
    rw [parents] at hp
    obtain ⟨i,rfl⟩ := hp
    rw [keys]
    exact fun _ h => mem_iUnion.mpr ⟨i,h⟩

lemma used_disjoint {S T} (hd : Disjoint S T) : Disjoint (used S) (used T) := by
  rw [disjoint_left]
  rintro _ ⟨A,x,rfl,hx⟩ ht
  obtain ⟨i,hi⟩ := x.keys_ne
  exact disjoint_left.mp hd (hx hi) ((Item.mem_used (x := ⟨A,x⟩)).mp ht hi)

namespace Board

instance : SemilatticeSup Board where
  toPartialOrder := PartialOrder.lift items (fun _ _ => Board.ext)
  sup b c := {
    items := b.items ∪ c.items
    finite := b.finite.union c.finite
    closed := fun p hp => hp.elim
      (fun h => (b.closed p h).trans subset_union_left)
      (fun h => (c.closed p h).trans subset_union_right)
  }
  le_sup_left _ _ := subset_union_left
  le_sup_right _ _ := subset_union_right
  sup_le _ _ _ := union_subset

instance : OrderBot Board where
  bot := ⟨∅,finite_empty, fun _ h => h.elim⟩
  bot_le _ := empty_subset _

instance : Inhabited Board := ⟨⊥⟩

lemma le_def {b c : Board} : b ≤ c ↔ b.items ⊆ c.items := Iff.rfl
lemma items_sup (b c : Board) : (b ⊔ c).items = b.items ∪ c.items := rfl
lemma items_bot : (⊥ : Board).items = ∅ := rfl

lemma slots_sup (b c : Board) : (b ⊔ c).slots = b.slots ∪ c.slots := image_union ..
lemma slots_bot : (⊥ : Board).slots = ∅ := image_empty _

lemma slots_mono : Monotone slots := fun _ _ => image_mono

lemma mem_slots {p : Item} {b : Board} : p.slot ∈ b.slots ↔ p ∈ b.items :=
  Item.injective_slot.mem_set_image

lemma slots_finite (b : Board) : b.slots.Finite := b.finite.image _

lemma slots_used (b : Board) : b.slots ⊆ used univ := by
  rintro _ ⟨p,_,rfl⟩
  exact Item.mem_used.mpr (subset_univ _)

/-- Restrict a board to items supported on the given allocation. -/
def restrict (b : Board) (S : Set ℕ) : Board where
  items := {p ∈ b.items | p.2.keys ⊆ S}
  finite := b.finite.sep _
  closed p hp _ hq := ⟨b.closed p hp.1 hq, (Paid.keys_of_parent hq).trans hp.2⟩

lemma restrict_le (b : Board) (S) : b.restrict S ≤ b := fun _ hp => hp.1

lemma slots_restrict (b : Board) (S) : (b.restrict S).slots = b.slots ∩ used S := by
  ext
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨mem_slots.mpr hp.1, Item.mem_used.mpr hp.2⟩
  · rintro ⟨⟨p,hp,rfl⟩,hs⟩
    exact mem_slots.mpr ⟨hp,Item.mem_used.mp hs⟩

lemma slots_restrict_used (b : Board) (S) : (b.restrict S).slots ⊆ used S := by
  rw [slots_restrict]
  exact inter_subset_right

/-- Extend a board by one item. -/
def add (b : Board) (p : Item) (h : p.2.parents ⊆ b.items) : Board where
  items := insert p b.items
  finite := b.finite.insert _
  closed := by
    rintro q (rfl | hq)
    · exact h.trans (subset_insert _ _)
    · exact (b.closed _ hq).trans (subset_insert _ _)

lemma le_add (b : Board) (p h) : b ≤ b.add p h := subset_insert _ _

lemma items_add (b : Board) (p h) : (b.add p h).items = insert p b.items := rfl

lemma slots_add (b : Board) (p h) : (b.add p h).slots = insert p.slot b.slots :=
  image_insert_eq

private lemma eventually_of_parents (p : Item)
    (h : ∀ᶠ b : Board in atTop, p.2.parents ⊆ b.items) :
    ∀ᶠ b : Board in atTop, p ∈ b.items := by
  obtain ⟨b,hb⟩ := h.exists
  filter_upwards [eventually_ge_atTop (b.add p hb)] with c hc
  exact hc (mem_insert _ _)

lemma eventually_mem (p : Item) : ∀ᶠ b : Board in atTop, p ∈ b.items := by
  obtain ⟨A,x⟩ := p
  induction x with
  | leaf =>
    apply eventually_of_parents
    exact .of_forall fun b => by dsimp; rw [Paid.parents]; exact empty_subset _
  | frag _ _ _ _ _ ih =>
    apply eventually_of_parents
    filter_upwards [eventually_all.mpr ih] with b hb
    rw [Paid.parents]
    exact range_subset_iff.mpr hb

end Board

variable {S : Set ℕ}

lemma ReadsOnly.eventually_board {α : Type*} {f : Ω → α} (h : Uses S f) :
    ∀ᶠ b : Board in atTop, ReadsOnly b.slots f := by
  obtain ⟨s,hs,hsub,hf⟩ := h
  have he : ∀ᶠ b : Board in atTop, ∀ i ∈ s, i ∈ b.slots := by
    rw [eventually_all_finite hs]
    intro i hi
    obtain ⟨A,p,rfl,_⟩ := hsub hi
    exact (Board.eventually_mem ⟨A,p⟩).mono (fun _ => Board.mem_slots.mpr)
  exact he.mono (fun _ h => ⟨s,hs,h,hf⟩)

lemma ReadsOnly.inter {s t : Set Slot} {α : Type*} {f : Ω → α}
    (h : ReadsOnly s f) (h' : ReadsOnly t f) : ReadsOnly (s ∩ t) f := by
  obtain ⟨u,hu,hf,hm⟩ := h.cyl.minimal
  exact ⟨u,hu,subset_inter (hm s h.dependsOn) (hm t h'.dependsOn),hf⟩

lemma Supported.eventually_board {G} {Q : Set (Test G)} (h : Supported (used S) Q) :
    ∀ᶠ b : Board in atTop, Supported b.slots Q := by
  have he : ∀ᶠ b : Board in atTop, ∀ t ∈ Q, ReadsOnly b.slots t.f :=
    (eventually_all_finite h.finite).mpr (fun t ht => (h.reads t ht).eventually_board)
  exact he.mono (fun _ => Supported.mk h.finite)

lemma Supported.eventually_restrict {G} {Q : Set (Test G)} (h : Supported (used S) Q) :
    ∀ᶠ b : Board in atTop, Supported (b.restrict S).slots Q := by
  filter_upwards [h.eventually_board] with b hb
  rw [Board.slots_restrict]
  exact ⟨h.finite,fun t ht => (hb.reads t ht).inter (h.reads t ht)⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.MT
