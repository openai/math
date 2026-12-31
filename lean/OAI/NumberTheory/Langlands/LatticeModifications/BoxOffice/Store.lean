module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Head.Loom
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice.Appointment
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice.Drawer
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice.Board
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AmberFlare
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Joint

/-!
# The Pose box office

Specialization to amber at a Mandate head. Requested season pass:
portrait, trade, homogeneous issuance; and suppose also active
layout lifts and (for paired appointments) coverage and discrepancy
conditions. We show:

* for each token, serves it at all sufficiently high rigs;
* for each decorous plot of the given head, grants a pairing
  of invoices with ties, again at all sufficiently high rigs
  (second after first).

The two calls can be combined by choosing rigs after posing a
finite list of token requests on either side.

Each appointment is for a pair of spanned mask weights. Prices are
the realized possession formula for the corresponding persona
when `Persona.Possession` applies. `Agency.award` brings in
the requested props and stages the appointment at a plot.
The award uses rational velocities.
The user is still to choose roles and arrange Mandate campaigns.

We don't issue the season pass here (would need a silver certificate, say).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice
open Wall Filter AG AG.Space

section Makers

variable {R : Roster} {S : Wall.Shape R} {σ : Type} [Finite σ]

abbrev garb (f : S.Flare) := f.base.ermine.weave f.graph
abbrev budget (f : S.Flare) := (garb f).budget f.m

variable [ChowBM R.k] [Biv (Space R.k)]
  [Good (pt R.k)] [MarkActionLaws R.p R.k R.n R.E]
  [WTProgram R]

abbrev creator [Orientation R.k] [ChainOrientation R.p R.k R.n R.E]
    [TileOrientation R.p R.k R.n R.E] (f : S.Flare) : Creator S := ⟨f.m, f.base.i, f.made⟩

lemma Creator.serves (c : Creator S) {m : Brocade S}
    {A : Ordnance S} {d : Dial S σ} {s : m.Seal A.D} {a n}
    (h : m.Issues A d s c.j a c.i c.make n)
    {u} (lift : d.Lifts u) :
    Serves m s n a u (c.price A d) := by
  intro t
  filter_upwards [h u lift t.U t.coin t.small]
  rintro X ⟨v, w, p, h₁, h₂, h₃, redeem⟩
  refine ⟨⟨v, w, p⟩, h₁, h₂, h₃, ?_⟩
  intro μ hμ
  change _ = μ.cost c.i c.j c.make t.weight
  rw [Ordnance.ChartBook.Stamp.cost_apply]
  exact redeem μ hμ

end Makers

open Mandate
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {P : Site l y}

variable [ChowBM l.ground.k] [Biv (Space l.ground.k)] [Good (pt l.ground.k)]
  [MarkActionLaws p l.ground.k S.n S.Emb] [WTProgram (l.roster Unit)]

variable [Orientation l.ground.k] [ChainOrientation p l.ground.k S.n S.Emb]
  [TileOrientation p l.ground.k S.n S.Emb]

/-- Season pass. -/
structure Store (H : Head P)
    (f : (shape H).Flare) (k : f.base.Chronicle) (n : ℕ+) : Prop where
  good : P.Good
  hom : Regalia.Homog (garb f) f.m
  portrait : (l.setting Unit).Portrait
  tradeAll (A : Ordnance (shape H)) :
    A.T = H.D.A.T → A.N = H.D.A.N → A.D.Portrait → A.Epoch → k.market.Trade A () n
  issues (d : Bool) :
    (dial H d).Valid → k.market.Issues H.D.A (dial H d) () f.m (garb f) f.base.i f.made n

namespace Store

theorem serves {H : Head P} {f k n}
    (s : Store H f k n)
    {d u} (lift : (dial H d).Lifts u) :
    Serves k.market () n (garb f) u (price H d (creator f)) :=
  (creator f).serves
    (s.issues d (drawer_valid s.good lift)) lift

variable [HaveLocale]

theorem trade {q : Plot P} {f k n} (s : Store q.H f k n)
    (dec : q.σ.Decorum) :
    k.market.Trade q.σ.A () n :=
  s.tradeAll _ rfl rfl (l.imprint_portrait q.σ.hΩ s.portrait) dec.epoch.some

theorem booked {q : Plot P} {f k n} (s : Store q.H f k n)
    (dec : q.σ.Decorum) {L : Layout P} {r}
    (cx : q.H.Covers L.hx k.market.aperture r)
    (cy : q.H.Covers L.hy k.market.aperture r)
    {φx φy : Credits l}
    (wx : Spanned (D := l.setting Unit) φx)
    (wy : Spanned (D := l.setting Unit) φy)
    {δ : ℝ} (nn : 0 ≤ δ)
    (gap : ∀ d : l.Imprint q.Ω, ‖φx.val d.left - φy.val d.right‖ ≤ δ) :
    ∀ᶠ X in atTop, ∀ᶠ Y in atTop,
      ∃ px : q.H.Invoice false X, ∃ py : q.H.Invoice true Y,
        Owed q.H false (creator f) φx px ∧
        Owed q.H true (creator f) φy py ∧
        q.Ties L (budget f r) δ px py := by
  obtain ⟨ux, x⟩ := cx
  obtain ⟨uy, y⟩ := cy
  have lx := x.lifts
  have ly := y.lifts
  have cl : k.market.Clearance (dial q.H false) ux L.hx r :=
    ⟨x.pos, ⟨x.pos.le, x.backs⟩, x.bounds⟩
  exact appointments dec (s.trade dec)
    (fun _ _ => k.portable ..) s.hom lx ly cl nn
    (s.serves lx) (s.serves ly) wx wy gap

end Store

/-- Paid placement pair. The price of these invoices can be collected
at all verified angles; horizontal placement simultaneous with
rig selection lets one use the small-invoice competition guarantee. -/
theorem Agency.award [HaveLocale] {B : Board} (b : Agency B l)
    (rat : P.s.Rational)
    {H : Head P} (hh : H.Enough B.c B.g.min)
    {L : Layout P} {Ω : Worth.Mask S} {μ} (hw : L.Good) (hf : L.Full μ)
    (pos : 0 < Worth.mass Ω Ω)
    {f k n} (s : Store H f k n)
    {r} (cx : H.Covers L.hx k.market.aperture r)
    (cy : H.Covers L.hy k.market.aperture r)
    {φx φy : Credits l}
    (wx : Spanned (D := l.setting Unit) φx)
    (wy : Spanned (D := l.setting Unit) φy)
    {δ : ℝ} (nn : 0 ≤ δ)
    (gap : ∀ d : l.Imprint Ω, ‖φx.val d.left - φy.val d.right‖ ≤ δ) :
    ∀ᶠ X in atTop, ∀ᶠ Y in atTop,
      ∃ (e : Billboard H L Ω X Y) (px : H.Invoice false X) (py : H.Invoice true Y),
        Owed H false (creator f) φx px ∧
        Owed H true (creator f) φy py ∧
        Placed B μ (budget f r) δ e.j px py := by
  obtain ⟨_, _, ok⟩ := b.cast rat s.good hh pos
  filter_upwards [s.booked (b.decorum ok) cx cy wx wy nn gap] with X h
  filter_upwards [h]
  rintro Y ⟨px, py, x, y, ties⟩
  obtain ⟨e, p⟩ := b.place ok s.good hw hf ties
  exact ⟨e, px, py, x, y, p⟩

end OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice
