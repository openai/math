module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register.Sticker
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Orchard.Road

/-!
# Economics in a single epoch

Criterion at one word and at a pair of words
(purchasing with local currency, in a common window).

A Deal is the criterion at a pair, asking for a uniform warming
property. The degree of uniformity matters for portfolios of deals
in different epochs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

open Filter Mirror Epic
open scoped Ac Topology

variable {I : Type} {U : UFrame I} {g : I → Gear}
variable {X Y Z : Wire g}

open Pillar (addC Cash Orchard)

variable {σ : Type}

def Dimmer (d : ℝ → ℝ) : Prop := ∀ e : ℝ, 0 < e → 0 < d e

def Par (c c' : Cash U) : Prop := c.unit =ᶠ[U.f] c'.unit

/-- Global conditions. -/
structure Weather (U : UFrame I) (O : Orchard σ) (L : Shelves g) : Prop where
  sound : O.Sound
  debit : ¬ O.credit
  stock : ∀ᶠ i in U.f, Stock (L i)

namespace Register

variable (O : Orchard σ)
  (p : Register U g O.S X) (q : Register U g O.S Y) (r : Register U g O.S Z)

/-- Good economics in one register at a given width. -/
structure Promising (L : Shelves g) (x : σ → ℝ) : Prop where
  wide : O.wide x
  fiscal : p.Fiscal (O.gross x)
  pay {a} : p.crate.Room a → O.weak x a → p.crate.value a = O.pay x a
  leak {a b t} :
    p.crate.Room a → p.crate.Room b → O.Valid a → O.Valid b → a ≤ b →
    O.leak x a b t →
      p.crate.value b - p.crate.value a ≤ t
  printable : p.Printable L

/-- Uniform warming condition. Require it in the range where
the increment has weak curvature even with the context subtracted
(after scaling by an aperture factor `m`).
Any upper bound `u` for the gross rate of the purchaser can be used
as reference unit for the shortfall and the earnings loss. -/
def Warm (L : Shelves g) (d : ℝ → ℝ) (x y : σ → ℝ) (f : Pair X Y Z) : Prop :=
  ∀ (a b : O.Fee) (m h : ℝ),
  O.Valid a → O.Live y b → 1 ≤ m →
  O.weak (m • y - x) (m • b - a) →
  0 < h → p.crate.Deep h →
  p.crate.Room (addC a h) → q.crate.Room (addC b h) → r.crate.Room (addC (a+b) h) →
  ∀ (u e : ℝ), 0 < u → O.gross y ≤ u → 0 < e →
    p.Honors q r L f a b (addC (a+b) h) (d e * h * u) (h * O.gross x - e * h * u * m ^ O.dim)

/-- Deal at one pair of words. Captures the case when the second word
is slow enough to share its earnings with the first. -/
structure Deal (L : Shelves g) (d : ℝ → ℝ) (x y : σ → ℝ) (f : Pair X Y Z) : Prop where
  ctx : p.Promising O L x
  slow : q.Promising O L y
  prod : r.Promising O L (x+y)
  blend : ∃ proto, p.Blend q r f proto
  par : Par p.money r.money
  dimmer : Dimmer d
  warm : p.Warm O q r L d x y f

/-- Receipt credential for a move, at a given fee. -/
def Authorized (L : Shelves g) (y : σ → ℝ) (b : O.Fee) (w : Move Y) : Prop :=
  ∃ (F : Wire g) (T : Plate g (pair Y F)),
    (∀ᶠ i in U.f, Tenant (L i) (F i) (T i) (w i)) ∧
    (q.wr F).Cleared (O.hot y) b T

end Register

/-- Turns gears into studios for the positive KS criterion. -/
def studios (g : I → Gear) (i : I) : Pillar.Studio where
  N := (g i).N
  C := (g i).C
  g := (g i).c

/-- Native yard, finite cap. -/
abbrev yard (O : Orchard σ) (D : ℝ) := O.native.yard D D

namespace Register

variable (O : Orchard σ)
  (p : Register U g O.S X) (q : Register U g O.S Y) (r : Register U g O.S Z)

/-- Output properties at one word. -/
structure Securities (L : Shelves g) (x : σ → ℝ) : Prop where
  shelved (c : Cash U) (D : ℝ) :
    Par c p.money → p.crate.Deep D →
    Pillar.Shelved (studios g) (yard O D) c x (p.sticker L)
  rank {b w} : p.Authorized O L x b w →
    ∀ᶠ i in U.f, (g i).c.rank (w i).carrier = 1
  raise {b b' w} : p.Authorized O L x b w → b ≤ b' → p.crate.Room b' →
    ∃ w', (∀ᶠ i in U.f, (g i).c.Beats (w i) (w' i)) ∧ p.Authorized O L x b' w'
  top (F : Wire g) (w : Move X) :
    (∀ᶠ i in U.f, Tenant (L i) (F i) ⊤ (w i)) → p.Authorized O L x 0 w
  scalar {D : ℝ} :
    p.crate.Deep D → p.money.pays
      (fun i => gap (p.sticker L (fun _ => D) i) (p.slice D i)) 0

/-- Output properties at a pair of words. Earns on arbitrary
full plates (with room; cap may be reached). On the native yard
move, this specializes to the horizontal earnings predicate. -/
structure Earns (L : Shelves g) (x y : σ → ℝ) (f : Pair X Y Z) : Prop where
  carry {a b w E H} :
    p.crate.Room a → q.crate.Room b → r.crate.Room (a+b) →
    q.Authorized O L y b w →
    p.Full a E → r.Full (a+b) H →
      p.money.pays (Earn f w E H) 0
  mono {a b w h E H} :
    O.Valid a → O.Live y b → 0 < h → r.crate.Room (addC (a+b) h) →
    q.Authorized O L y b w →
    p.Full a E → r.Full (addC (a+b) h) H →
      p.money.min (h * O.gross x) (Earn f w E H)
  earn {b w} : O.Live y b → q.crate.Room b → q.Authorized O L y b w →
    ∀ c D, Par c p.money → p.crate.Deep D →
      Pillar.Earn (studios g) (yard O D) c w f x (x+y) (p.sticker L) (r.sticker L)
        (show O.Note from ⟨y,b⟩)

end Register

/-- Earnings criterion in a single epoch. -/
class EpisodeKit : Prop where
  securities {I : Type} {U : UFrame I} {g : I → Gear} {L : Shelves g} {X : Wire g}
    {σ : Type} {O : Orchard σ} {p : Register U g O.S X} {x} :
    Weather U O L → p.Promising O L x → p.Securities O L x
  earns {I : Type} {U : UFrame I} {g : I → Gear} {L : Shelves g} {X Y Z : Wire g}
    {σ : Type} {O : Orchard σ} {p : Register U g O.S X}
    {q : Register U g O.S Y} {r : Register U g O.S Z} {d x y f} :
    Weather U O L → p.Deal O q r L d x y f → p.Earns O q r L x y f

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
