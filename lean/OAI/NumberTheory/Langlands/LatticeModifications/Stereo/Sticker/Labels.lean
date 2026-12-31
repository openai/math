module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Sticker
public import OAI.NumberTheory.Langlands.LatticeModifications.Scenery
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.FareChit
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore
import OAI.NumberTheory.Langlands.Settlement

/-!
# Width labels for gauge choices

Positive labels and chip speed
ordering on a Sticker in a single-card appointment, even for a palette
smaller than the card's. E.g. applies to Pearls (in particular, in a cofinal
test for Toll). This is about the *requests*: which labels we can work with;
not theorems verifying economic behavior on those labels.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Sticker

open PIT Supply Filter

variable {I : Type} {S : Theme I} {U : UFrame I}
variable (a : Sticker I) (m : S.Records) (c : Card U) (F : Face) (s : ℕ)

/-- Actual Badge labels for `a.word`, before adding zoom. -/
abbrev labels (i) := (m.tray i).base (a.bag i)
/-- Step part. -/
abbrev steps (i) := Tokens.pay (a.bag i \ (a.mark i).word)

abbrev cardSize (i : I) := (c.ticket i).draft.n

/-- Label profile: Badge widths, token-width bookkeeping, exponent comparison. -/
structure LabelProfile (i) : Prop where
  union : a.labels m i = insert ((a.mark i).badge s) (a.steps i)
  gap : (a.mark i).badge s ∉ a.steps i
  inventory : a.labels m i ⊆ (m.tray i).badges
  face : (a.labels m i).face ⊆ F
  zoom : ∀ b ∈ a.labels m i, (m.tray i).zoom b.lane = c.tempo.regime.seq i
  marker : ((a.mark i).badge s).q = thin (cardSize c i)
  step : ∀ b ∈ a.steps i, b.q = mesh (cardSize c i)
  /-- Marker (even of any other chosen palette/slot) has smaller exponent. -/
  priority : ∀ b ∈ a.steps i, ∀ G z, ((m.mark G i).badge z).exp < b.exp
  width : (a.steps i).width = (a.bag i).width

/-- Label profile plus era conditions. -/
structure LabelSeries : Prop where
  size : Tendsto (cardSize c) U.f atTop
  zoom : ∀ᶠ i in U.f, Tendsto c.tempo.regime.seq (c.tempo.regime.lo.inn i).f atTop
  profile : ∀ᶠ i in U.f, a.LabelProfile m c F s i
  width : HasWidth U F a.bag a.fare
  bag : c.tempo.regime.lo.Frozen a.bag
  labels : c.tempo.regime.lo.Frozen (a.labels m)
  exponents : ∀ i, Set.InjOn Badge.exp (m.tray i).badges
  range : ∀ i, ∀ b ∈ (m.tray i).badges, b.exp ∈ Set.Ioo (1/100) 1

private theorem priority_first (l : Lane) {t : Token} {k} (e : t.kind = .step k)
    (h : l.Listed t) (G z) :
    ((l.last G).badge z).exp < t.pay.exp := by
  apply Request.exp_lt.mpr
  unfold Request.priority
  refine Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨congrArg (· + 1) h.n, ?_⟩)
  apply Prod.Lex.toLex_lt_toLex.mpr
  rcases (show t.addr.batch ≤ l.n from h.batch).lt_or_eq with p|p
  · exact .inl p
  refine .inr ⟨p, Prod.Lex.toLex_lt_toLex.mpr (.inl ?_)⟩
  simp only [Kit.score, e, ofLex_toLex]
  exact (show (0:ℕ) < 2 from by decide)

variable {a m c F s}

private theorem profile {i : I} (h : Deck.Valid {c})
    (tray : m.tray i = Deck.tray {c} i)
    (lane : (m.tray i).last.lane = c.lane i)
    (mark : a.mark i = m.mark F i)
    (slots : (a.mark i).slots = {s})
    (sub : (a.mark i).word ⊆ a.bag i)
    (tokens : a.bag i ⊆ (Deck.kit {c} i).tokens)
    (plain : (a.bag i).Plain) (fit : (a.bag i).Fits F)
    (width : F.supports (a.bag i).width)
    (strip : Tokens.Steps (a.bag i \ (a.mark i).word)) :
    a.LabelProfile m c F s i := by
  have ev : a.labels m i = (a.bag i).pay := plain.base _
  have inv : a.labels m i ⊆ (m.tray i).badges := by
    rw [ev,tray]; exact plain.badges (h.tray_names _) tokens
  have last (G) : m.mark G i = (c.lane i).last G := by rw [← lane]; rfl
  have step : ∀ b ∈ a.steps i, b.q = mesh (cardSize c i) ∧
      ∀ G z, ((m.mark G i).badge z).exp < b.exp := by
    intro b hb
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨k,e⟩ := strip t ht
    obtain ⟨_, r, g⟩ := Deck.tokens_iff.mp (tokens (Finset.sdiff_subset ht))
    cases Finset.mem_singleton.mp r
    constructor
    · simp only [Token.pay_q, Token.fee₀, e, g.n]
      rfl
    intro G z
    rw [last]
    exact priority_first _ e g G z
  constructor
  · have e := Tokens.pay_union (A := a.bag i \ (a.mark i).word) (B := (a.mark i).word)
    rw [Finset.sdiff_union_of_subset sub,Marker.pay,slots,Finset.image_singleton,
      Finset.union_comm, Finset.singleton_union] at e
    exact ev.trans e
  · intro b
    have := (step _ b).2 F s
    rw [← mark] at this
    exact (lt_irrefl _ this)
  · exact inv
  · rw [ev]; exact plain.face fit width
  · intro b hb
    have p := inv hb
    rw [tray] at p ⊢
    obtain ⟨_, r, e⟩ := Deck.tray_lane.mp (Tray.of_badge p).1
    cases Finset.mem_singleton.mp r
    rw [← e]
    exact h.zoom _ r
  · rw [mark,last,Marker.badge_q]
    rfl
  · exact fun b hb => (step b hb).1
  · exact fun b hb => (step b hb).2
  · rw [steps,strip.pay_width,Tokens.width_sdiff sub,Marker.width,sub_zero]

/-- Lit sticker on a single ticket: actual label profile and era
conditions. E.g. sticker on a Pearl in such a year system. -/
theorem lit_labels (h : a.Lit (m.station U F)) (mark : a.mark = m.mark F)
    (t : c.tempo.Valid) (tray : m.tray =ᶠ[U.f] Deck.tray {c})
    (slots : F.slots = {s}) :
    a.LabelSeries m c F s := by
  have v := Deck.valid_singleton c t
  have n := Finset.singleton_nonempty c
  have e : Deck.last {c} = c := Finset.mem_singleton.mp (v.last_mem n)
  have tokens : ∀ᶠ i in U.f, a.bag i ⊆ (Deck.kit {c} i).tokens := by
    filter_upwards [tray,h.allowed.valid] with i r p
    change a.bag i ⊆ (Deck.tray {c} i).kit.tokens
    rwa [← r]
  have bag := (v.freeze tokens).mono (v.epoch_le (Finset.mem_singleton_self c))
  refine ⟨t.design.tendsto,t.regime.fresh,?_,h.width.to_approach rfl,bag,?_,?_,?_⟩
  · filter_upwards [tray,v.last_ticket n,h.marked,tokens,h.plain,h.allowed.fits,
      h.width.current,h.strip] with i tr lt mk inv p f w st
    exact profile v tr (by rw [tr,lt,e]; rfl) (congrFun mark i) (mk.2.trans slots)
      mk.1.subset inv p f w st
  · exact (bag.comp Tokens.pay).congr (h.plain.mono fun _ p => (p.base _).symm)
  · exact fun _ _ h _ k => Tray.exp_injective h k
  · intro i _ h
    obtain ⟨r,rfl⟩ := (Tray.of_badge h).2
    exact r.expo.2

end OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Sticker
