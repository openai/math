module

public import OAI.NumberTheory.Langlands.LatticeModifications.WeaveBook
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Pegged

/-!
The column and row labels of a dust cell run at the pace of
the marked word, not faster.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply

open Dust Vacuum Finset

/-- Labels copiable in both row/column arrays. -/
structure Label (c : Cell Badge) (a : Badges) : Prop where
  lower : c.A ⊆ a
  higher (b) : b ∈ a → b ∈ c.A ∨ ∃ j ∈ c.G, b ∈ j

namespace Label
variable {c : Cell Badge} {a : Badges}

theorem base (c : Cell Badge) : Label c c.A :=
  ⟨Finset.Subset.rfl,fun _ h => .inl h⟩

theorem row (c : Cell Badge) (j : Badges) (g : j ∈ c.G) :
    Label c (c.A ∪ j) :=
  ⟨subset_union_left, fun _ h => (mem_union.mp h).imp_right fun b => ⟨_,g,b⟩⟩

variable {T : Tray} {Y : Tokens} {m : Marker} {s : ℕ}
variable (L : Label (T.cell Y) a)

theorem sub {b} (L : Label c a) (n : c.Fits b) : a ⊆ b := by
  intro x hx
  rcases L.higher _ hx with k | ⟨_,g,k⟩
  · exact n.sub k
  exact mem_powerset.mp (n.grains g) k

include L

theorem mark (y : T.kit.Marked Y m) (s₀ : s ∈ m.slots) :
    m.badge s ∈ a :=
  L.lower (mem_biUnion.mpr ⟨_,y.subset (Marker.token_mem s₀),mem_singleton_self _⟩)

theorem account (n : T.Names) (valid : Y ⊆ T.kit.tokens)
    (y : T.kit.Marked Y m) {b : Badge} (hb : b ∈ a) :
    (∃ t ∈ Y, b.slot = t.slot) ∧
      (∀ s ∈ m.slots, b.slot = s → b ≠ m.badge s → T.lags b (m.badge s)) := by
  rcases L.higher _ hb with k | ⟨_,g,k⟩
  · obtain ⟨t,h,e⟩ := mem_biUnion.mp k
    have eq := (Token.base_slot (n.listed (valid h)).2 e).2
    refine ⟨⟨_,h,eq⟩, fun s hs e' ne => ?_⟩
    have d : t ∉ m.word := by
      intro ht
      obtain ⟨s',-,rfl⟩ := Marker.mem_word.mp ht
      have : s' = s := eq.symm.trans e'
      subst s'
      exact ne (mem_singleton.mp e)
    obtain ⟨_,_,rfl⟩ := Token.base_core e
    exact Tray.lags_core (y.before _ (mem_sdiff.mpr ⟨h,d⟩) _ (Marker.token_mem hs))
  · obtain ⟨t,h,e⟩ := mem_biUnion.mp g
    have eq := (Token.grain_slot (n.listed (valid h)).2 e k).2
    refine ⟨⟨_,h,eq⟩, fun s hs _ _ => ?_⟩
    have d : t ∉ m.word := by
      intro ht
      obtain ⟨_, -,rfl⟩ := Marker.mem_word.mp ht
      exact notMem_empty _ e
    obtain ⟨_,_,_,rfl⟩ := Token.grain_core e k
    exact Tray.lags_core (y.before _ (mem_sdiff.mpr ⟨h,d⟩) _ (Marker.token_mem hs))

variable {R : ℝ} {F : Face}

theorem slots (n : T.Names) (y : TestWord F T.kit R Y m) : a.slots = m.slots := by
  apply Subset.antisymm
  · intro s hs
    obtain ⟨b,h,rfl⟩ := mem_image.mp hs
    obtain ⟨_,p,e⟩ := (L.account n y.valid y.marked h).1
    rw [e,← y.pay_slots,Y.pay_slots]
    exact mem_image_of_mem _ p
  exact fun s hs => mem_image.mpr ⟨_, L.mark y.marked hs, m.badge_slot s⟩

theorem unit {r : RateCard} (o : r.Sorted T)
    (n : T.Names) (y : TestWord F T.kit R Y m) :
    r.unit a = r.scale.unit m :=
  r.unit_mark (L.slots n y) (fun s hs =>
    o.top (L.sub (n.fits y.valid)) (L.mark y.marked hs) (m.badge_slot s)
      (fun _ b => (L.account n y.valid y.marked b).2 s hs))

end Label
end OAI.NumberTheory.Langlands.LatticeModifications.Supply
