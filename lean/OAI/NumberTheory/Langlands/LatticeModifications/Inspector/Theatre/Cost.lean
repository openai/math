module
public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Year
public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.EchoUnits.Metrics

/-!
# The rank pairing for Echo

Two year tests in a frame with the same limiting width: a loose
one, and a strict one on adding the vacancy. Use the "cash"
mechanism to compare scores from the two tests. We set up the
pairing of Metrics; in the actual system we can get it valid
(`EchoBand.valid`), and the relation in an upper system (Seat)
is equivalent to that after mapping to actual.

With the hole negligible we can also get comparison in the
opposite direction on suitable pairs of scores; crucial to get
pairs in tune (`fuse` here, used with wax stamps).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Inspector

open KH Supply PIT Emission Filter _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place Filigree
open scoped _root_.Topology Ac
set_option autoImplicit false
attribute [local instance] Podium.minusQ

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {B : Backdrop}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  (T : Theatre h U y) {W : WireSys B.N} {g : Rise l Unit}

namespace Theatre
open EchoUnits
variable {x : Qty}

variable (W) (A D : I → Tokens) (n : I → Marker)

abbrev tallyDial : Dial U.f where
  L i := B.Cuts S W (glyph T.d A i)
  unit i := T.t.unit B.gears (glyph T.d A i)
  pos _ := T.t.unit_pos ..

abbrev cashDial : Dial U.f where
  L i := W.op.pred (b.coin (glyph T.d A i) ⊗ₒ b.tap (glyph T.d D i))
  unit := T.sta.unit n
  pos i := (T.sta.s i).unit_pos _

abbrev contest : Pairing (T.tallyDial W A) (T.tallyDial W (duo A D)) (T.cashDial W A D n) where
  pad _ k := b.pad _ k
  cash _ k := b.cash _ _ k
  pad_bot _ := b.pad_bot _
  cash_bot _ := b.cash_bot _ _
  pad_sup _ _ _ := b.pad_sup _ _ _
  cash_sup _ _ _ := b.cash_sup _ _ _ _

variable {W}

abbrev tally := T.tallyDial m.outpost.sys A
abbrev matchUp := T.contest m.outpost.sys A D n

lemma glyph_sup {α : Type} (u : α → EchoScore S I W) (s : Finset α) :
    T.atGlyph A (s.sup u) = s.sup fun j => T.atGlyph A (u j) := by
  funext i
  simp [atGlyph, Finset.sup_apply]

lemma glyph_onto : Function.Surjective
    (fun k : EchoScore S I W => T.atGlyph A k) := by
  classical
  intro x
  refine ⟨fun i w => if p : glyph T.d A i = w then p ▸ x i else ⊥, ?_⟩
  funext i
  simp [atGlyph]

lemma tune_join {α : Type} (s : Finset α) (X Y : α → EchoScore S I W)
    (h : ∀ j ∈ s, T.InTune A D n (X j) (Y j)) :
    T.InTune A D n (s.sup X) (s.sup Y) := by
  change (T.contest W A D n).Tune (T.atGlyph A (s.sup X)) (T.atGlyph (duo A D) (s.sup Y))
  rw [glyph_sup, glyph_sup]
  exact (T.contest W A D n).join _ _ _ h

lemma space_hear (e : W.Emb m.outpost.sys) (X Y : EchoScore S I W) :
    T.space A (hear e X) (hear e Y) = T.space A X Y :=
  funext fun _ => congrArg (· / _) (e.dist_app _ _)

lemma tune_hear (e : W.Emb m.outpost.sys) (X Y : EchoScore S I W) :
    T.InTune A D n (hear e X) (hear e Y) ↔ T.InTune A D n X Y := by
  unfold InTune
  have h (a d q : Sigils) (x : B.Cuts S W a) (y : B.Cuts S W q) :
      rdist (b.pad d (e x)) (b.cash a d (e y)) = rdist (b.pad d x) (b.cash a d y) := by
    rw [← b.app_pad, ← b.app_cash]
    exact e.op.dist_app _ _
  simp only [atGlyph, hear, h]

/-- Extraction works if there's even a witness after mapping. -/
lemma tune_elicit [W.Attained] (e : W.Emb m.outpost.sys)
    {X : T.Scores} {V : EchoScore S I W}
    (t : T.InTune A D n X (hear e V)) :
    T.InTune A D n (elicit b T.d A D V) V := by
  unfold InTune at t ⊢
  have h := t.const_mul 2
  rw [mul_zero] at h
  refine squeeze_zero (fun i => div_nonneg (rdist_nonneg ..)
    ((T.sta.s i).unit_pos _).le) ?_ h
  intro i
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (b.extract_cash _ _ e _ (T.atGlyph A X i)) ((T.sta.s i).unit_pos _).le

variable {T} {A D} {n}

lemma pitch_of_valid [QLinear B.N] (w : T.SetUp) (p : (T.matchUp A D n).Valid) :
    T.Pitch A D n where
  word _ := w.stay.word_marker
  join := T.tune_join A D n
  bound e X Y X' Y' t u := by
    rw [← T.space_hear A e, ← T.space_hear (duo A D) e]
    exact p.bound ((T.tune_hear A D n e _ _).mpr t)
      ((T.tune_hear A D n e _ _).mpr u)

end Theatre

variable [QLinear B.N]

namespace Theatre
open EchoUnits
variable {x : Qty}

abbrev echoHole (A D : I → Tokens) (n : I → Marker) (i) :=
  b.hole (glyph T.d A i) (glyph T.d D i)
    (T.atGlyph (duo A D) T.plan i) / T.sta.unit n i

/-- Matched frame appointments at A and its strict promotion A ∪ D. -/
structure EchoBand (x : Qty) (A D : I → Tokens) (n : I → Marker) : Prop where
  stable : b.Stable m.outpost.sys
  frame : Pad.Frame T.sta x A D n
  medal : T.Medal x A n
  strict : T.Medal x (duo A D) n
  hole : Low U.f (T.echoHole A D n) 0

variable {T} {A D : I → Tokens} {n : I → Marker}

lemma Medal.scale (r : T.Medal x A n) :
    ∀ᶠ i in U.f, ∀ z : ℝ,
      z * (B.fuel S).ribbon (glyph T.d A i) / T.sta.unit n i =
      z / (T.tally A).unit i := by
  filter_upwards [r.unit] with i hi
  intro z
  rw [hi, mul_comm z, mul_div_mul_left _ _ ((B.fuel S).ribbon_pos _).ne']

namespace EchoBand
variable (e : T.EchoBand x A D n)
include e

lemma setup : T.SetUp := e.medal.setup

lemma vacancy : Ticker T.d T.f D := ticker_vacancy e.setup e.frame

lemma tier : Tier T.d T.f 3 x (duo A D) n :=
  (e.setup.stay.tier e.frame.strict).drop (by decide)

lemma cat : ∀ᶠ i in U.f, CatWords (A i) (D i) (duo A D i) :=
  e.frame.fits.disj.mono fun _ h => ⟨h, rfl⟩

lemma glyph_cat : ∀ᶠ i in U.f,
    CatWords (glyph T.d A i) (glyph T.d D i) (glyph T.d (duo A D) i) := by
  filter_upwards [e.cat, e.medal.receipts, e.vacancy.receipts e.setup.stay.valid, e.strict.receipts]
    with i h a d s
  rw [a.cash, d.cash, s.cash]
  exact h.pay.zoom_in _

lemma valid : (T.matchUp A D n).Valid where
  pad X Y := by
    filter_upwards [e.medal.scale] with i k
    exact (congrArg (· / T.sta.unit n i)
      (e.stable.gap_pad (glyph T.d D i) (X i) (Y i))).trans (k _)
  cash X Y := by
    apply Low.of_ae
    filter_upwards [e.strict.scale] with i k
    exact (div_le_div_of_nonneg_right
      (e.stable.gap_cash_le (glyph T.d A i) (glyph T.d D i) (X i) (Y i))
      ((T.sta.s i).unit_pos (n i)).le).trans (k _).le

end EchoBand

section
variable (C : Dial U.f)
private abbrev col (x : C.Sq) := C.g ⊤ x
private abbrev row (x : C.Sq) := C.g x ⊥
end

/-- The rank actually charged (in normalized units). -/
abbrev postage (T : Theatre h U y) (A : I → Tokens) (X : (T.tally A).Sq) (i : I) :=
  rk (α := m.outpost.Cuts S (glyph T.d A i)) (X i) / (T.tally A).unit i

omit [QLinear B.N] in
private lemma postage_eq (X : (T.tally A).Sq) :
    T.postage A X = row (T.tally A) X := by
  funext i
  let v : m.outpost.Cuts S (glyph T.d A i) := X i
  change rk v / _ = gap v ⊥ / _
  rw [gap, inf_bot_eq, show rk (⊥ : m.outpost.Cuts S (glyph T.d A i)) = 0 from
    RankPP.rk_bot m.outpost.sys.toRankPP, sub_zero]

namespace EchoBand
variable (e : T.EchoBand x A D n)
include e

lemma postage_bound {X Y} (t : (T.matchUp A D n).Tune X Y) :
    Low U.f (T.postage A X) (T.postage (duo A D) Y) := by
  rw [postage_eq, postage_eq]
  exact e.valid.compare t (T.matchUp A D n).bot

private lemma pad_col (X : (T.tally A).Sq) :
    Low U.f (col _ ((T.matchUp A D n).left X)) (T.postage A X) := by
  apply Low.of_ae
  filter_upwards [e.medal.scale] with i k
  exact ((congrArg (· / T.sta.unit n i)
    (e.stable.col_pad (glyph T.d D i) (X i))).trans (k _)).le

local notation "R" => duo A D

/-- Cash of Y still has codimension at least normalized rank of Y
(up to arbitrary error) when Y spends negligibly beyond the plan. -/
private lemma cash_col (Y : (T.tally R).Sq)
    (s : (T.tally R).Below Y (T.atGlyph R T.plan)) :
    Low U.f (T.postage R Y) (col _ ((T.matchUp A D n).right Y)) := by
  let c := col _ ((T.matchUp A D n).right Y)
  let j := T.echoHole A D n
  let g := (T.tally R).g Y (T.atGlyph R T.plan)
  have p : Low U.f (c + j + g) c := by
    rw [add_assoc, add_comm]
    exact (e.hole.absorb s.low).absorb (.refl _)
  refine (Low.of_ae ?_).trans p
  filter_upwards [e.strict.scale] with i k
  have h' := div_le_div_of_nonneg_right
    (e.stable.col_cash_ge (glyph T.d A i) (glyph T.d D i)
      (Y i) (T.atGlyph R T.plan i)) (show 0 ≤ T.sta.unit n i from
      ((T.sta.s i).unit_pos (n i)).le)
  rw [add_div, add_div, k, k] at h'
  exact h'

/-- Sufficient conditions to come into tune. One direction of
inclusion up to error (pad ≤ cash) follows using the widening of X.
To go back, it suffices that codimension of pad doesn't exceed
codimension of cash (up to error); compare to the respective postages. -/
lemma fuse (X : (T.tally A).Sq) (Y : (T.tally R).Sq)
    (pay : Low U.f (T.postage A X) (T.postage R Y))
    (fits : (T.tally R).Below Y (T.atGlyph R T.plan))
    (bump : (T.tally R).Below Y (fun i => KH.widen m.outpost
      (glyph T.d D i) (glyph T.d R i) (X i))) :
    (T.matchUp A D n).Tune X Y := by
  refine Dial.Below.close_of_col ?_ ((e.pad_col X).trans (pay.trans (e.cash_col Y fits)))
  refine Dial.below ((Low.of_ae ?_).trans bump.low)
  filter_upwards [e.glyph_cat, e.strict.scale] with i c k
  exact (div_le_div_of_nonneg_right
    (e.stable.gap_pad_cash_le c (X i) (Y i))
    ((T.sta.s i).unit_pos (n i)).le).trans (k _).le

end EchoBand
end Theatre

namespace Theatre
open EchoUnits
variable {x : Qty}

variable {A D : I → Tokens} {n : I → Marker} {a : District g} {z : ℚ}

private abbrev forecast (w : Sigils) (a : District g) (z : ℚ) :=
  a.rent (T.t.sched.pigment w.forget) z

variable {T}

private theorem forecast_tendsto (r : T.Medal x A n)
    (c : Continuous (Function.uncurry a.rent)) :
    Tendsto (fun i => T.forecast (glyph T.d A i) a z) U.f
      (𝓝 (a.rent (T.t.sched.paint T.f (fun j => (x j : ℝ))) z)) := by
  have w : Tendsto (fun i (j : T.f) => ((A i).pay.width j : ℝ)) U.f
      (𝓝 (fun j => (x j : ℝ))) :=
    tendsto_pi_nhds.mpr fun j =>
      Rat.isEmbedding_coe_real.tendsto_nhds_iff.mp (tendsto_pi_nhds.mp r.paytrend j)
  have p : Tendsto (fun i => T.t.sched.pigment (glyph T.d A i).forget) U.f
      (𝓝 (T.t.sched.paint T.f (fun j => (x j : ℝ)))) := by
    refine ((((T.t.sched.paint T.f).continuous_of_finiteDimensional.tendsto _).comp
      w)).congr' ?_
    filter_upwards [r.receipts] with i h
    rw [h.cash, Badges.forget_withZoom]
    exact T.t.sched.paint_width h.on.face
  exact (c.tendsto _).comp (p.prodMk_nhds tendsto_const_nhds)

/-- An in-tune pair transfers the balance estimate. Both rents tend
to the same number, since widths tend to the same x. -/
theorem EchoBand.reprice (e : T.EchoBand x A D n)
    (c : Continuous (Function.uncurry a.rent))
    {X Y} (t : (T.matchUp A D n).Tune X Y)
    (b : a.Balanced (o := m.outpost) U T.venue z
      (w := glyph T.d (duo A D)) Y) :
    a.Balanced (o := m.outpost) U T.venue z (w := glyph T.d A) X := by
  have h : Low U.f (T.postage (duo A D) Y)
      (fun i => T.forecast (glyph T.d (duo A D) i) a z) :=
    fun ε p => (b ε p).mono fun i hi => (div_le_iff₀ (T.t.unit_pos _ _)).mpr hi
  have k := h.trans (Low.of_tendsto (forecast_tendsto e.strict c)
    (forecast_tendsto e.medal c))
  exact fun ε p => ((e.postage_bound t).trans k ε p).mono
    fun i hi => (div_le_iff₀ (T.t.unit_pos _ _)).mp hi

end Theatre
end OAI.NumberTheory.Langlands.LatticeModifications.Inspector
