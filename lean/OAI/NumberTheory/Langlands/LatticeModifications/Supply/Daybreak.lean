module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.TrayStock

/-!
# Early lanes with batch priority
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply


open Filter

def Kit.Struck (K : Kit) (F : Face) (b : ℕ) (A : Tokens) :=
  ∃ m, K.Marked A m ∧ m.For F ∧ m.addr.batch = b ∧ (A \ m.word).Steps

def Kit.Breaks (K : Kit) (l : Lane) :=
  ∀ t ∈ K.tokens, ∀ b, b < t.addr.batch →
    ∀ j, K.key (l.addr b j) < K.key t.addr

variable {I : Type}

structure Daybreak (U : UFrame I) (K : I → Kit) (F : Face) (l : I → Lane) : Prop where
  growing : Growing U l
  has : ∀ᶠ i in U.f, (K i).Has F (l i)
  breaks : ∀ᶠ i in U.f, (K i).Breaks (l i)

private theorem lt_lex {α β : Type} [LinearOrder α] [LinearOrder β]
    {x x' : α} {y y' : β} (h : x ≤ x') (k : y < y') :
    toLex (x,y) < toLex (x',y') :=
  Prod.Lex.toLex_lt_toLex.mpr ((lt_or_eq_of_le h).imp_right fun e => ⟨e,k⟩)

variable {U : UFrame I} {d : Deck U} {F : Face}

theorem Deck.Valid.daybreak (v : d.Valid) (c : d.Covers F) (n : d.Nonempty) :
    Daybreak U d.kit F d.first.lane := by
  have ha := v.first_mem n
  refine ⟨v.growing ha,.of_forall (d.has c ha),v.focus.mono fun i f => ?_⟩
  intro t ht b l j
  obtain ⟨_,hb,h⟩ := Deck.tokens_iff.mp ht
  rw [v.listed_key hb h,v.key ha rfl rfl]
  have p := (f.cmp ha hb).mp (v.first_le hb)
  exact speedKey.strictMono (lt_lex p.2.1 (lt_lex p.1 l))

theorem Roster.Decks.daybreak {x : Roster I} (h : x.Decks d F) :
    Daybreak U x.kit F d.first.lane := by
  have g := h.valid.daybreak h.covers h.nonempty
  exact ⟨g.growing,(h.kit.and g.has).mono fun _ w => w.1 ▸ w.2,
    (h.kit.and g.breaks).mono fun _ w => w.1 ▸ w.2⟩

theorem Kit.Breaks.before {K : Kit} {l} (h : K.Breaks l)
    {m : Marker} (s : m.slots = F.slots) (a : m.word ⊆ K.tokens)
    {b} (g : F.Nonempty → b < m.addr.batch) (j) :
    K.Before (l.cell b j) m.word := by
  intro t x u y
  have z : F.Nonempty := by
    obtain ⟨_,i,_⟩ := Marker.mem_word.mp y
    rw [s] at i
    exact (Finset.mem_image.mp i).imp fun _ => And.left
  rw [Kit.score,Kit.score,Lane.cell_addr x]
  exact Prod.Lex.toLex_lt_toLex.mpr (.inl (h _ (a y) _
    (by rw [Marker.addr_of_mem y]; exact g z) _))

end OAI.NumberTheory.Langlands.LatticeModifications.Supply
