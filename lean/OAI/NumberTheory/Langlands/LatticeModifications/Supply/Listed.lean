module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Deck

/-!
# Token incidence

`Lane.Listed`: convenient characterization of membership.
Ticket lookup lemmas.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply

namespace Face

variable {F : Face} {c : Col} {s : ℕ}

theorem mem_slots : s ∈ F.slots ↔ ∃ k, (s,k) ∈ F := by
  simp [Face.slots]

theorem slot_mem (h : c ∈ F) : c.1 ∈ F.slots := mem_slots.mpr ⟨_, h⟩

theorem onSlots_singleton :
    c ∈ F.onSlots {s} ↔ c ∈ F ∧ c.1 = s := by
  simp [onSlots]

end Face

namespace Lane

/-- Membership certificate. -/
structure Listed (l : Lane) (t : Token) : Prop where
  n : t.addr.n = l.n
  name : t.addr.lane = l.name
  batch : t.addr.batch ≤ l.n
  role : t.addr.role ≤ l.n
  slot : t.slot ∈ l.shape.slots
  step {k} : t.kind = .step k →
    (t.slot,k) ∈ l.shape ∧ t.idx < l.capacity t.addr.batch * l.n.factorial
  dust {F} : t.kind = .dust F → F = l.shape.onSlots {t.slot} ∧ t.idx < l.capacity t.addr.batch
  mark {k low} : t.kind = .mark k low → (t.slot,k) ∈ l.shape ∧ t.idx < l.n

variable {l : Lane} {t : Token} {b r : ℕ}

theorem mem_tokens_iff :
    t ∈ l.tokens ↔ ∃ b ≤ l.n, ∃ r ≤ l.n, t ∈ l.cell b r := by
  simp [tokens, batch, makeBatch, cell]

theorem mem_cell_iff :
    t ∈ l.cell b r ↔
      ((∃ c ∈ l.shape, ∃ i < l.capacity b * l.n.factorial, l.step b r c i = t) ∨
        (∃ s ∈ l.shape.slots, ∃ i < l.capacity b, l.dust b r s i = t)) ∨
      ∃ c ∈ l.shape, ∃ low, ∃ i < l.n, l.mark b r c low i = t := by
  simp [cell, makeCell, or_assoc]

theorem cell_addr (h : t ∈ l.cell b r) : t.addr = l.addr b r := by
  rcases mem_cell_iff.mp h with
    (⟨_,_,_,_,rfl⟩ | ⟨_,_,_,_,rfl⟩) | ⟨_,_,_,_,_,rfl⟩ <;> rfl

theorem listed_step (hb : b ≤ l.n) (hr : r ≤ l.n) {c i} (hc : c ∈ l.shape)
    (hi : i < l.capacity b * l.n.factorial) : l.Listed (l.step b r c i) :=
  ⟨rfl,rfl,hb,hr,Face.slot_mem hc, by rintro _ ⟨⟩; exact ⟨hc,hi⟩,
   (fun h => by cases h), (fun h => by cases h)⟩

theorem listed_dust (hb : b ≤ l.n) (hr : r ≤ l.n) {s i} (hs : s ∈ l.shape.slots)
    (hi : i < l.capacity b) : l.Listed (l.dust b r s i) :=
  ⟨rfl,rfl,hb,hr,hs,(fun h => by cases h),
   by rintro _ ⟨⟩; exact ⟨rfl,hi⟩, (fun h => by cases h)⟩

theorem listed_mark (hb : b ≤ l.n) (hr : r ≤ l.n) {c i} (hc : c ∈ l.shape)
    (low) (hi : i < l.n) : l.Listed (l.mark b r c low i) :=
  ⟨rfl,rfl,hb,hr,Face.slot_mem hc,(fun h => by cases h),
   (fun h => by cases h), by rintro _ _ ⟨⟩; exact ⟨hc,hi⟩⟩

theorem listed (h : t ∈ l.tokens) : l.Listed t := by
  obtain ⟨_, hb, _, hr, h⟩ := mem_tokens_iff.mp h
  rcases mem_cell_iff.mp h with
    (⟨_,hc,_,hi,rfl⟩ | ⟨_,hs,_,hi,rfl⟩) | ⟨_,hc,_,_,hi,rfl⟩
  · exact listed_step hb hr hc hi
  · exact listed_dust hb hr hs hi
  · exact listed_mark hb hr hc _ hi

theorem Listed.cell (h : l.Listed t) : t ∈ l.cell t.addr.batch t.addr.role := by
  apply mem_cell_iff.mpr
  rcases t with ⟨⟨n,name,b,r⟩,s,k,i⟩
  have hn : n = l.n := h.n
  have hx : name = l.name := h.name
  subst n name
  cases k with
  | step =>
    obtain ⟨a,b⟩ := h.step rfl
    exact .inl (.inl ⟨_,a,_,b,rfl⟩)
  | dust =>
    obtain ⟨e,b⟩ := h.dust rfl
    change _ = l.shape.onSlots {s} at e
    cases e
    exact .inl (.inr ⟨_,h.slot,_,b,rfl⟩)
  | mark =>
    obtain ⟨a,b⟩ := h.mark rfl
    exact .inr ⟨_,a,_,_,b,rfl⟩

theorem Listed.mem (h : l.Listed t) : t ∈ l.tokens :=
  mem_tokens_iff.mpr ⟨_, h.batch, _, h.role, h.cell⟩

theorem Listed.dust_nonempty (h : l.Listed t) {F} (hf : t.kind = .dust F) : F.Nonempty := by
  obtain ⟨k,hk⟩ := Face.mem_slots.mp h.slot
  rw [(h.dust hf).1]
  exact ⟨_, Face.onSlots_singleton.mpr ⟨hk,rfl⟩⟩

end Lane

namespace Tray

variable {T T' : Tray} {p : Ticket} {t : Token}

theorem Names.mono (n : T'.Names) (s : T ⊆ T') : T.Names := Set.InjOn.mono s n

theorem Names.lookup (n : T.Names) (hp : p ∈ T) : T.lookup p.name = p := by
  have : ∃ q ∈ T, q.name = p.name := ⟨p,hp,rfl⟩
  exact n (Classical.epsilon_spec this).1 hp (Classical.epsilon_spec this).2

theorem tokens_iff :
    t ∈ T.kit.tokens ↔ ∃ p ∈ T, p.lane.Listed t :=
  Finset.mem_biUnion.trans (exists_congr fun _ => and_congr_right fun _ => ⟨Lane.listed, Lane.Listed.mem⟩)

theorem Names.listed (n : T.Names) (h : t ∈ T.kit.tokens) :
    let p := T.lookup t.addr.lane
    p ∈ T ∧ p.lane.Listed t := by
  obtain ⟨p,hp,h⟩ := tokens_iff.mp h
  rw [show t.addr.lane = p.name from h.name, n.lookup hp]
  exact ⟨hp,h⟩

theorem tokens_mono (s : T ⊆ T') : T.kit.tokens ⊆ T'.kit.tokens :=
  Finset.biUnion_subset_biUnion_of_subset_left _ s

theorem lookup_eq (n : T'.Names) (s : T ⊆ T') (h : t ∈ T.kit.tokens) :
    T.lookup t.addr.lane = T'.lookup t.addr.lane := by
  obtain ⟨p,hp,h⟩ := tokens_iff.mp h
  rw [show t.addr.lane = p.name from h.name, (n.mono s).lookup hp, n.lookup (s hp)]

theorem kit_mono (n : T'.Names) (s : T ⊆ T') : T.kit ≤ T'.kit :=
  ⟨tokens_mono s, fun t h => by simp only [kit, zoom, lookup_eq n s h]⟩

theorem Names.eraseZoom (n : T.Names) : T.eraseZoom.Names := by
  intro p hp q hq e
  obtain ⟨p,pT,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨q,qT,rfl⟩ := Finset.mem_image.mp hq
  rw [n pT qT e]

theorem lookup_eraseZoom (n : T.Names) (hp : p ∈ T) :
    T.eraseZoom.lookup p.name = p.eraseZoom :=
  n.eraseZoom.lookup (Finset.mem_image_of_mem _ hp)

theorem tokens_eraseZoom (T : Tray) :
    T.eraseZoom.kit.tokens = T.kit.tokens := by
  simp only [eraseZoom, kit, Finset.image_biUnion]
  rfl

end Tray

variable {I : Type} {U : UFrame I} {D D' : Deck U}

theorem Deck.Valid.tray_names (v : D.Valid) (i) : (D.tray i).Names := by
  intro p hp q hq e
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hq
  rw [v.names ha hb e]

-- No decidable equality needed.
theorem Deck.tray_mono (s : D ⊆ D') (i) : D.tray i ⊆ D'.tray i :=
  Finset.image_subset_image s

theorem Deck.kit_mono (v : D'.Valid) (s : D ⊆ D') (i) : D.kit i ≤ D'.kit i :=
  Tray.kit_mono (v.tray_names i) (Deck.tray_mono s i)

theorem Deck.Valid.lookup (v : D.Valid) (i) {a} (ha : a ∈ D) :
    (D.tray i).lookup a.name = a.ticket i :=
  (v.tray_names i).lookup (Finset.mem_image_of_mem _ ha)

end OAI.NumberTheory.Langlands.LatticeModifications.Supply
