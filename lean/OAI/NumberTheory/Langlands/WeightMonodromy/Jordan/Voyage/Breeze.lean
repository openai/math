module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Voyage.Dial
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Rail.Strips
public import OAI.NumberTheory.Langlands.WeightMonodromy.PackLaw
public import OAI.NumberTheory.Langlands.Layout.Carves
public import OAI.NumberTheory.Langlands.Layout.Stitch
public import OAI.NumberTheory.Langlands.LayoutImage

/-!
# Jordan diagram interface before rigging

A theorem `Breeze` taking a two-scale `Journey` to `DD`.
This abstracts constructing the Fleet from packing, tilt laws and coincidence.
Its inputs isolate the arithmetic (including sparse incidence).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Voyage

open Arena

open Sparse Restr Incidence Real
open scoped Ac

variable {V A G : Type} {P : PhaseData G}
variable {C : Ac.{0}} [Abel C] [Measured C]

/-- An inhabited sheet with its parameters. -/
structure Chart (P : PhaseData G) where
  Cell : Type
  [fincell : Fintype Cell]
  Q : Meshed G Cell
  f : ℕ
  k : ℕ
  sheet : Q.Sheet P f k

attribute [instance] Chart.fincell

namespace Chart

variable (m : Chart P)

abbrev Slot := m.Q.Vert
abbrev Piece := m.Q.Piece P
abbrev stack : m.Piece → Stack G := m.Q.stack P

/-- Normalized height multiplier. -/
def coeff : ℝ := m.Q.highOrd 1 * m.k * (P.L / P.e)

def alt (H s : ℝ) : ℝ := m.coeff * H * exp s

/-- Small tilt height variation and tame contacts. -/
structure Sharp (p : Dial) (H : ℝ) : Prop where
  narrow (i : m.Cell) :
    p.Narrow (m.alt H (m.Q.cell i).lo) (m.alt H (m.Q.cell i).hi)
  tame (g) (hg : g ∈ m.Q.S) (k) (hk : k ∈ m.Q.S) (eq : P.row g = P.row k) (ne : g ≠ k) :
    P.contact g k = P.L / P.e

def Full : Prop := P.support m.Q.S = Set.univ ∧ m.coeff = 1

/-- Slot-pack defect controlled at depth `d`. -/
def Ready (p : Dial) (H d : ℝ) : Prop :=
  ∃ b, P.ContactLE m.Q.S b ∧ 100 * m.Q.highOrd H * b * exp m.Q.I.hi ≤ p.γ * d

end Chart

/-- Sheet with tags on slots and orbit tags on pieces. -/
structure Wing (P : PhaseData G) (b : Board) (h : b.High) where
  chart : Chart P
  tag : chart.Slot → b.H h
  orbit : chart.Piece → b.O h
  tag_ok (i) : b.orb h (tag i) = orbit (chart.Q.pieceOf P i)

namespace Wing

variable {b b' : Board} {h : b.High} {h' : b'.High}

/-- Corresponding stacks. -/
structure Aligned (w : Wing P b h) (w' : Wing P b' h')
    (g : b.O h → b'.O h') (j : ℤ) : Prop where
  coeff : w.chart.coeff = w'.chart.coeff
  forth (i) : ∃ i', (w.chart.stack i).Shift P j (w'.chart.stack i') ∧
    g (w.orbit i) = w'.orbit i'
  back (i') : ∃ i, (w.chart.stack i).Shift P j (w'.chart.stack i')

end Wing

/-- Arithmetic schedule for one scale. -/
structure Course (P : PhaseData G) (b : Board) (H floor : ℝ) where
  dial : Dial
  wing (h) : Wing P b h
  wide : 1 ≤ H
  coeff (h) : 1 ≤ (wing h).chart.coeff
  floor_le (h) : floor ≤ (wing h).chart.Q.I.lo
  ready (h) : (wing h).chart.Ready dial H dial.thick
  late (h) : b.Late h → (wing h).chart.Ready dial H dial.step
  sharp (h) : ¬ b.Late h → (wing h).chart.Sharp dial H
  match_critical (h h') (hc : ¬ b.Late h) (hc' : ¬ b.Late h') (g)
      (m : b.Match h h' g) :
    (wing h).Aligned (wing h') g 0
  match_late (h h') (hl : b.Late h) (hl' : b.Late h') (g)
      (m : b.Match h h' g) :
    ∃ j, (wing h).Aligned (wing h') g j

/-- Environment at a wild place, including base window of unit degree. -/
structure Sky (C : Ac.{0}) [Abel C] [Measured C] (V A : Type) [Fintype A] (P : PhaseData G) where
  W : World V A G
  v : V
  loc : PlaceDiagram C A G
  n : ℝ
  base : PlaceDiagram.SheetBase W v loc n P
  full : Zone
  one : full.size * n = 1
  packed {z : Station A} (ok : z.Ok W v) : loc.PacksAll n z P

variable [Fintype A] {b : Board} {H floor : ℝ}

/-- At one scale and one horizontal position. Low layouts,
compatibility with slot layouts and auxiliary data. -/
structure Hull (s : Sky C V A P) (z : Station A) (c : Course P b H floor) where
  ok : z.Ok s.W s.v
  eqH : z.H = H
  thick : c.dial.thick ≤ s.full.size
  low (l : b.Low) : Layout (s.full.atW (s.loc.slab z.x)) (b.L l)
  ε : ℝ
  small : 2 * ε ≤ c.dial.γ * z.H
  defect (l) : (low l).defect (len C) ≤ ε
  stitch (l h) :
    (low l).Stitch (len C)
      ((s.loc.slotLayout z (c.wing h).chart.Q s.full.lo s.full.hi).map (c.wing h).tag)
      (b.Edge l h) ε
  budget (h) (hc : ¬ b.Late h) :
    Fintype.card (c.wing h).chart.Cell * (c.dial.mesh : ℝ) * (10 * ε) ≤ c.dial.γ * z.H
  cells (h) (hc : ¬ b.Late h) (l u) : (low l).Carves (len C)
    (s.loc.cells z (c.wing h).chart.Q P s.full.lo s.full.hi u) ε
  age (h) (hc : ¬ b.Late h) (l) {t} (ht : t ∈ Set.Icc 0 1) : (low l).Carves (len C)
    (s.loc.age z (c.wing h).chart.Q P s.full.lo s.full.hi t) ε
  aux (h) (hc : ¬ b.Late h) : ∃ m : Chart P,
    Disjoint (P.support (c.wing h).chart.Q.S) (P.support m.Q.S) ∧
      ∀ l, ∀ t ∈ Set.Icc 0 1,
        (low l).Carves (len C) (s.loc.age z m.Q P s.full.lo s.full.hi t) ε

def Sky.station (s : Sky C V A P) (H : ℝ) (x : A → ℝ) : Station A :=
  ⟨H, x, s.W.hub s.v x⟩

structure Journey (s : Sky C V A P) {b₁ b₂ : Board} (link : Link b₁ b₂) where
  rail : Rail A
  addr : s.W.addr s.v = some rail.a
  floor : ℝ
  c₁ : Course P b₁ rail.h floor
  c₂ : Course P b₂ rail.H floor
  order : c₂.dial.γ ≤ c₁.dial.γ
  sep : c₂.dial.thick ≤ c₁.dial.step
  thick : c₁.dial.thick ≤ s.full.size
  large : Hull s (s.station rail.H rail.big) c₂
  strip (i) : Hull s (s.station rail.h (rail.strip i)) c₁
  late (h h') (hl : b₂.Late h) (hl' : b₁.Late h') (g)
      (m : link.MatchLate h h' g) :
    (c₂.wing h).chart.Full ∧ ∃ j, (c₂.wing h).Aligned (c₁.wing h') g j
  low (l l') (g) (m : link.MatchLow l l' g) :
    ∃ U : b₂.L l → Sb (s.full.atW (s.loc.slab rail.big)),
      (len C).Spans U (c₂.dial.γ * rail.H) ∧
      (∀ a, U a ≤ (large.low l).image a) ∧
      ∀ i a, ((s.loc.shrink rail.big (rail.strip i)).seg s.full.lo s.full.hi).Sends
        (U a) (((strip i).low l').image (g a))

/-- Jordan via Breeze. -/
def Breeze : Prop :=
  ∀ {C : Ac.{0}} [Abel C] [Measured C] {V A G : Type} [Fintype A]
    [Finite G] [Nonempty G] {P : PhaseData G} (s : Sky C V A P)
    {b₁ b₂ : Board} (link : Link b₁ b₂) (a : Journey s link)
    (ε η : ℝ), 1000 * a.c₁.dial.γ ≤ ε → 1000 * a.c₂.dial.γ ≤ η →
      ∃ M : ℝ, 0 < M ∧ ∀ ℓ : Length C ℝ, (∀ U, ℓ U = M⁻¹ * len C U) →
        Nonempty (DD ℓ link ε η)

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Voyage
