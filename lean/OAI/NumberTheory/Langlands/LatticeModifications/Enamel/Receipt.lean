module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enamel.Skein
public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Pigment
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.TrayStock

/-!
# Calibration at the literal endpoint (Paper 5)

Here: what's checked at one ticket.
Think of `S.base d A` as the ordinary factors of a word A (including
the faster companions), and `S.dust d A` as the grains, each named by
its ordinary increment. Both extend from single tokens by union.

Throughout `S` is a scheme; `d` a draft (not the geometric dimension,
which corresponds to `S.fan` here).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enamel

open Supply Easel

def weight (Y : Badges) : ℚ :=
  ∑ x ∈ Y, x.q

/-- Actual width. -/
def net (S : Scheme) (d : Draft) (A : Tokens) : ℚ :=
  weight (S.base d A) - ∑ g ∈ S.dust d A, weight g / S.fan.val

/-- Absolute width (grains even counted before division). -/
def load (S : Scheme) (d : Draft) (A : Tokens) : ℚ :=
  weight (S.base d A) + ∑ g ∈ S.dust d A, weight g

/-- Sum of squares. -/
def variance (S : Scheme) (d : Draft) (A : Tokens) : ℚ :=
  (∑ x ∈ S.base d A, x.q ^ 2) + ∑ g ∈ S.dust d A, weight g ^ 2

/-- All chips at a token. -/
def ink (S : Scheme) (d : Draft) (t : Token) : Badges :=
  S.base d {t} ∪ (S.dust d {t}).biUnion id

/-- Bound for size of elementary increments. -/
def delta (S : Scheme) (d : Draft) : ℚ :=
  ((2 : ℚ) + S.fan.val) * mesh d.n

/-- One dust token. `Y`: faster companions. `G`: grains.
`M = 2^v`, `z = 1/M`. -/
structure Parcel (S : Scheme) (h : Dials) (Y : Badges) (G : Finset Badges) : Prop where
  companions : Y.card = 4 * h.M
  quarters : ∀ x ∈ Y, x.q = h.z / 4
  grains : G.card = 2 * h.M
  size : ∀ g ∈ G, g.card = S.fan.val ∧ (∀ x ∈ g, x.q = h.z) ∧
    weight g / S.fan.val = h.z
  bill : weight Y = 1 ∧ (∑ g ∈ G, weight g / S.fan.val) = 2
  apart : ∀ g ∈ G, ∀ g' ∈ G, g ≠ g' → Disjoint g g'
  faster : ∀ x ∈ Y, ∀ g ∈ G, ∀ y ∈ g, x.exp < y.exp

/-- Formats of the packets or coins. -/
def stamp (S : Scheme) (d : Draft) (t : Token) (Y : Badges) (G : Finset Badges) : Prop :=
  match t.kind with
  | .step _ =>
    t.width S.col = mesh d.n ∧ G = ∅ ∧ ∃ x, Y = {x} ∧ x.q = (dials d).enlarged
  | .mark .. =>
    t.width S.col = 0 ∧ G = ∅ ∧ Y = {S.tag d t} ∧ (S.tag d t).q = (dials d).z
  | .dust _ =>
    t.width S.col = -1 ∧ Parcel S (dials d) Y G

/-- Factor assignment and widths. -/
structure Receipt (S : Scheme) (d : Draft) (inv : Tokens) : Prop where
  sizes : 0 < (dials d).z ∧ (dials d).z ≤ mesh d.n ∧
    mesh d.n ≤ (dials d).enlarged ∧ (dials d).enlarged ≤ 2 * mesh d.n
  issue : ∀ t ∈ inv, stamp S d t (S.base d {t}) (S.dust d {t})
  chips : ∀ t ∈ inv, ∀ x ∈ ink S d t, x.col = S.col ∧ x.q ≤ delta S d
  fresh : ∀ t ∈ inv, ∀ u ∈ inv, t ≠ u → Disjoint (ink S d t) (ink S d u)
  grains : ∀ A ⊆ inv, ∀ g ∈ S.dust d A, S.arity g = S.fan ∧ weight g ≤ delta S d
  width : ∀ A ⊆ inv, A.width S.col ≤ net S d A ∧ net S d A < A.width S.col + mesh d.n

structure Scan (S : Scheme) (d : Draft) (m : ℕ) (T : Tray) : Prop where
  scans : ∀ t ∈ T.kit.tokens, ∀ x ∈ ink S d t,
    x ∈ T.badges ∧ (1/100 < x.exp ∧ x.exp < 1) ∧ T.micro x = zoomMicro m
  positions : ∀ t ∈ T.kit.tokens, ∀ u ∈ T.kit.tokens,
    ∀ x ∈ ink S d t, ∀ y ∈ ink S d u,
      (x.exp = y.exp → x = y) ∧
      ((T.kit.score t < T.kit.score u ∨ row t < row u) → y.exp < x.exp)

/-- Stripe capacity, microscope assignment, exponent order, permanent marker. -/
structure Layout (S : Scheme) (p : Ticket) (T : Tray) : Prop
    extends Scan S p.draft p.zoom T where
  stocks : T.kit.tokens = p.lane.tokens ∧ ∀ t ∈ T.kit.tokens, t.addr.n = p.draft.n
  ample : Ample p.lane
  last : ∃ t ∈ T.kit.tokens, t.kind = .mark S.col.2 false ∧ stripes p.draft.n ≤ row t ∧
    (T.mark S.face).word = {t}

end OAI.NumberTheory.Langlands.LatticeModifications.Enamel
