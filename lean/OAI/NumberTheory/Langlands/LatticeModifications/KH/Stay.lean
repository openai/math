module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Load
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Tranche
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Invoice
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Pressing

/-!
# Eligible decks

Seasonal configurations for reading KH horizontally.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH
open Supply PIT Emission Filter Lander
open scoped _root_.Topology Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}

/-- Unary configuration. No record. Season at both level and epoch. -/
structure Visit (l : S.Scope p) (U : UFrame I) (y : ℕ → S.QuakeShape) where
  d : Deck U
  T : I → Terrain l y
  t : Terrain l y
  f : Face
  g : Face
  fits : ∀ᶠ i in U.f, Terrain.Fits f (T i)
  final : Terrain.Fits f t
  climate : Terrain.Climate U f T t
  winter : Terrain.Season.In f T d.epoch
  under : d.Under f
  covers : d.Covers g
  sub : g ⊆ f
  unary : ∃ j, g.slots = {j}

namespace Visit
variable (v : Visit l U y)

theorem valid : v.d.Valid := v.under.valid

theorem season : Terrain.Season U v.f v.T :=
  ⟨v.fits,_,v.final,v.climate⟩

theorem nonempty : v.g.Nonempty := by
  obtain ⟨j,e⟩ := v.unary
  exact Finset.image_nonempty.mp (show v.g.slots.Nonempty from by simp [e])

end Visit

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script}

/-- Visit with a record on the deck, OK at the plate. -/
structure Stay (P : Lander.Plate l E s) (U : UFrame I) (y : ℕ → S.QuakeShape)
    extends Visit l U y where
  r : (s.theme I).Records
  ok : (P.film.patch T).OK d r

namespace Stay

variable {P : Lander.Plate l E s} (v : Stay P U y)

abbrev sta : PIT.Station I := v.r.station U v.g

theorem tray : ∀ᶠ i in U.f, (v.r i).tray = v.d.tray i := v.ok.tray

theorem kit : ∀ᶠ i in U.f, v.sta.K i = v.d.kit i :=
  v.tray.mono fun _ h => congrArg Tray.kit h

theorem sound : ∀ᶠ i in U.f, (v.r i).Sound := v.ok.sound v.valid

variable {q : Fuel}

theorem age (p : P.Warm q) {e} (w : ∀ᶠ i in U.f, 1 ≤ e i) :
    (P.film.years e).Age U (P.buttons e) (fun _ => q.d) v.d v.g v.r :=
  (p.hearth v.season w).lights v.under v.winter v.ok v.nonempty v.covers

variable {A : I → Tokens} {m : I → Marker} {x : Qty}

theorem word_marker :
    ∀ᶠ i in U.f, wordAt (v.r i) (A i) = glyph v.d A i :=
  v.tray.mono fun _ h => congrArg (letters · _) h

theorem tier (a : OrdMark v.sta x A m) : Tier v.d v.g 5 x A m := by
  refine ⟨⟨a.white,by cases a.width; exact ⟨‹_›,‹_›,‹_›,‹_›⟩,
    ⟨?_,a.allowed.fits⟩,?_,a.gate,a.trim⟩,a.plain⟩
  · filter_upwards [v.kit,a.allowed.valid] with i k t
    rw [k] at t
    exact t
  · filter_upwards [v.kit,a.marked] with i k t
    rw [k] at t
    exact t

end Stay

theorem Receipt.slots {d : Deck U} {g : Face} {x : Qty} {A : I → Tokens} {i}
    (h : Receipt d g x A i) (w : g.White x) : (A i).pay.slots = g.slots := by
  apply Finset.Subset.antisymm h.on.slots
  intro j hj
  obtain ⟨c,pos⟩ := (h.white w).positive j hj
  by_contra nj
  apply pos.ne'
  exact Finset.sum_eq_zero fun _ hb => ite_eq_right fun e =>
    nj (Finset.mem_image.mpr ⟨_,hb,congrArg Prod.fst e⟩)

namespace Stay

variable {P : Lander.Plate l E s} (v : Stay P U y) {q : Fuel}

theorem fueled (p : P.Warm q) :
    (P.film.patch v.T).Fueled U q (fun i => (v.T i).sched) :=
  (p.hearth (e := fun _ => 1) v.season (.of_forall fun _ => le_rfl)).fueled

theorem unit [SprintKit] (p : P.Warm q) (pos : 0 < q.d) (dim : q.d = S.clock.totalDim)
    {A m x b} (a : Tier v.d v.g b x A m) :
    ∀ᶠ i in U.f, v.sta.unit m i = q.ribbon (glyph v.d A i) *
      (v.T i).unit q.gears (glyph v.d A i) := by
  have depot := Deposited.of_season pos v.winter v.under
  filter_upwards [card_match_unit (v.fueled p) v.ok,depot.aligned,a.allowed.valid,
    a.marked,a.plain,a.load.receipts v.valid] with i match_unit aligned sub marked plain fee
  have badges := plain.badges (v.valid.tray_names i) sub
  apply (match_unit _ (marked.1.subset.trans sub)).trans
  rw [fee.cash,Terrain.unit_withZoom,
      ← aligned.sorted.marked marked.1 badges ((fee.slots a.white).trans marked.2.symm)]
  exact aligned.unit dim badges

end Stay

namespace Visit
variable (v : Visit l U y)

/-- Currency word. -/
abbrev letters (A : I → Tokens) := glyph v.d A

lemma valid_letters {x A} (a : Load v.d v.g x A) (w : v.g.White x) :
    ∀ᶠ i in U.f, (v.letters A i).Nonempty := by
  filter_upwards [a.receipts v.valid] with i h
  have n : (A i).pay.Nonempty := Finset.image_nonempty.mp (show (A i).pay.slots.Nonempty from by
    rw [h.slots w]; exact v.nonempty.image _)
  rw [letters, h.cash]
  exact n.image _

end Visit

theorem Tier.drop {d : Deck U} {g x b A m} (h : Tier d g b x A m) {b'} (e : b' ≤ b) :
    Tier d g b' x A m :=
  ⟨⟨h.white,by cases h.width; exact ⟨‹_›,‹_›,‹_›,‹_›⟩,h.allowed,h.marked,
    h.gate.mono fun _ z a => e.trans (z a),h.trim⟩,h.plain⟩

abbrev Held.stay [GenericKit.{0}] [VelocityKit.{0}] {B : Backdrop} {o : Outpost B}
    {l : S.Scope o.p} {P : Lander.Plate l E s} {d : Deck U} {T : I → Terrain l y}
    {t f g r e} (h : Held (o := o) P d T t f g r e) : Stay P U y :=
  ⟨⟨d,T,t,f,g,h.fits,h.final,h.climate,h.winter,h.under,h.covers,h.sub,h.unary⟩,r,h.ok⟩

end OAI.NumberTheory.Langlands.LatticeModifications.KH
