module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Pressure

/-!
# Regular layouts of pressure bands

We cut a band into many thin cells; a recipe with these rows is
the basic pressure test.

* `Groups`, `Row` = group and row indices.
* `Band.cell` = the row's band.
* `Band.layout` = the resulting recipe.
* `Journey` = affordable layout.
* `Linked` = affordable comparison, at the macro level.
* `Fires` = cross threshold at one target; for use with Steam.

Mass convention: the band's given mass m is **per cell**!
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Analysis.Langlands
open Logic.Langlands.Pulse Real

variable [Scope] [Clock]

section
variable [Tick]

/-- Number of groups. -/
def groupCount := ⌈cap^20⌉₊

instance : NeZero groupCount := by
  have hc : 0 < cap := one_pos.trans_le cap_ge
  exact ⟨(Nat.ceil_pos.mpr (pow_pos hc 20)).ne'⟩

abbrev Groups := Fin groupCount

abbrev Row := Groups × Bool

def rowIdx : Row ≃ Fin (Fintype.card Row) := Fintype.equivFin _

namespace Band

variable (b : Band)

/-- Row band. -/
def cell (i : Row) : Band where
  t := b.t + (rowIdx i).val * (b.w / Fintype.card Row)
  w := b.w / Fintype.card Row
  m := b.m

@[simp] lemma cell_m (i : Row) : (b.cell i).m = b.m := rfl

/-- Recipe in a regular layout. -/
def layout (L : Mill) (s : Side) {A : Alphabet} (σ : Type) [Fintype σ] [Nonempty σ]
    (x : ∀ c : Band, σ → (L.slot s c).Flag A) : Recipe L A where
  side := s
  m := b.m
  groups := Groups
  modes := σ
  band := b.cell
  x i := x _ i.2

end Band
end

/-- A subwindow with the same mass. -/
structure Band.Within (u b : Band) : Prop where
  eq_mass : u.m = b.m
  left : b.t ≤ u.t
  right : u.t + u.w ≤ b.t + b.w

/-- Prime weight. -/
def pMass (p : Nat.Primes) : ℝ := log p.val / p.val

/-- A bad set with negligible mass relative to the macro-width. -/
def Rare (b : ∀ [Tick], Band) (P : ∀ [Tick], Finset Nat.Primes) : Prop :=
  Negligible base (glim ((∑ p ∈ P, pMass p) / b.w))

def zone (g : ℝ) (p : Nat.Primes) : Prop := |log p.val - g| ≤ 2

/-- Affordable layout. -/
structure Journey (L : ∀ [Tick], Mill) (s : ∀ [Tick], Side)
    (b : ∀ [Tick], Band) : Prop extends Bench L s b where
  row (i : ∀ [Tick], Row) : Bench L s (b.cell i)

/-- Enough range, gap and budget to compare any two cells. -/
structure Linked (L : ∀ [Tick], Mill) (s : ∀ [Tick], Side) (b c : ∀ [Tick], Band) : Prop where
  left : Negligible fuel (glim (b.other s / c.m))
  right : Negligible fuel (glim (c.other s.flip / b.m))
  threshold : Often (L.threshold + 1 ≤ Band.gap s b c)
  good : Often (∀ p, zone (Band.gap s b c) p → L.K.good p)

variable {L : ∀ [Tick], Mill} {s : ∀ [Tick], Side}
variable {A : ∀ [Tick], Alphabet}

/-- Edge test sufficient to get a send lower bound of t. Macro b is the
source, c is the target macro; target window v (perhaps c itself).
Modes and rows come from a layout recipe; test on all rows for one mode. -/
def Fires (b c : ∀ [Tick], Band) {v : ∀ [Tick], Band}
    (x : ∀ [Tick] (i : Row), (L.slot s (b.cell i)).Flag A)
    (y : ∀ [Tick], (L.slot s.flip v).Flag A)
    (t : ∀ [Tick], ℝ) : Prop :=
  Moderate base (glim t) ∧
  ∃ (P : ∀ [Tick], Finset Nat.Primes) (t' : ∀ [Tick], ℝ),
    Rare b P ∧ Moderate base (glim t') ∧
    ∀ (i : ∀ [Tick], Row) (p : ∀ [Tick], Nat.Primes) (_ : Often (zone (Band.gap s b c) p))
      (_ : Often (0 < (shot s p).area ((b.cell i).shape L.D s) (v.shape L.D s.flip))),
    (Often (p ∉ P) → ink t ≤ ink (hit (shot s p) (x i) y)) ∧
    (Often (p ∈ P) → ink t' ≤ ink (hit (shot s p) (x i) y))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
