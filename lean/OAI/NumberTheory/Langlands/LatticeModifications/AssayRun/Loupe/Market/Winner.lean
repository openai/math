module

public import OAI.NumberTheory.Langlands.LatticeModifications.AssayRun.Market
import OAI.NumberTheory.Langlands.LatticeModifications.TokensMS.Physical
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Incidence

/-!
# Fastest price for marked words

At a Year Market in the binary-dust convention, take any marked token word
(all tokens in stock and in marker slots). Its marker unit equals the
physical gauge on any of the constituent positive badge words, at the marker
badges. Those are the truly fastest badges in their slots.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.AssayRun

open Supply Finset

namespace Loupe

variable {I Leg : Type} [Fintype Leg] {c : ClockData Leg}
    {L : Loupe I} {i : I} {S : Script} {r : S.Record}
    {q : Gears} {s : Schedule c} {A : Tokens} {m : Marker} {B : Badges}


/-- Winner for a marked word, through its whole interval of dust grains. -/
lemma Market.winner (p : L.Market i r q s)
    (words : A ⊆ r.tray.kit.tokens) (fits : ∀ t ∈ A, t.slot ∈ m.slots)
    (mark : r.tray.kit.Marked A m)
    (lo : r.tray.base A ⊆ B)
    (hi : B ⊆ r.tray.base A ∪ (r.tray.dust A).biUnion fun X => X) :
    B ⊆ L.pool ∧ m.slots = B.slots ∧ L.First i B m.badge ∧
    r.scale.unit m = L.gauge i q B s m.badge := by
  let d (t : Token) := (r.tray.lookup t.addr.lane).draft
  have from_token : ∀ b ∈ B, ∃ t ∈ A, b ∈ t.allBadges (d t) ∧ b.slot = t.slot := by
    intro b hb
    obtain ⟨t, a, h⟩ : ∃ t ∈ A, b ∈ t.allBadges (d t) := by
      rcases mem_union.mp (hi hb) with base|dust
      · obtain ⟨t, a, h⟩ := mem_biUnion.mp base
        exact ⟨t, a, mem_union_left _ h⟩
      · obtain ⟨X, h, bX⟩ := mem_biUnion.mp dust
        obtain ⟨t, a, g⟩ := mem_biUnion.mp h
        exact ⟨t, a, mem_union_right _ (mem_biUnion.mpr ⟨X, g, bX⟩)⟩
    exact ⟨t, a, h, (Token.all_slot (p.names.listed (words a)).2 h).2⟩
  have sub : B ⊆ L.pool := by
    rw [← p.badges]
    intro b hb
    obtain ⟨_, a, h, _⟩ := from_token b hb
    exact p.names.allBadges (words a) h
  have token : ∀ z ∈ m.slots, m.token z ∈ m.word := fun _ h => mem_image_of_mem _ h
  have base z : m.badge z ∈ (m.token z).base (d (m.token z)) := mem_singleton_self _
  have mem : ∀ z ∈ m.slots, m.badge z ∈ B := fun z h =>
    lo (mem_biUnion.mpr ⟨_, mark.subset (token z h), base z⟩)
  have slots : m.slots = B.slots := by
    refine Subset.antisymm (fun z h => mem_image.mpr ⟨_, mem z h, m.badge_slot z⟩) ?_
    intro z hz
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hz
    obtain ⟨_, a, _, s⟩ := from_token b hb
    exact s.symm ▸ fits _ a
  refine ⟨sub, slots, p.first sub ?_ ?_, p.marker _ (mark.subset.trans words) slots⟩
  · exact fun z h => Badges.mem_atSlot.mpr ⟨mem z (slots ▸ h), m.badge_slot z⟩
  · intro z h b hb ne
    obtain ⟨bB, rfl⟩ := Badges.mem_atSlot.mp hb
    obtain ⟨t, a, bt, bst⟩ := from_token b bB
    refine TokensMS.lags mark.before (mem_sdiff.mpr ⟨a, ?_⟩)
      (token _ (slots ▸ h)) bt (mem_union_left _ (base _))
    intro tmark
    obtain ⟨w, _, rfl⟩ := mem_image.mp tmark
    apply ne
    rw [show b.slot = w from bst]
    change b ∈ ({m.badge w} : Badges) ∪ (∅ : Finset Badges).biUnion _ at bt
    simpa using bt

end Loupe
end OAI.NumberTheory.Langlands.LatticeModifications.AssayRun
