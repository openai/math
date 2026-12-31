module

public import OAI.NumberTheory.Langlands.LatticeModifications.Offer

/-!
# Representing saturated joins

The ordinary library or a point jet is represented in each evaluation, simultaneously.
The arrays and the pressure may instead use mean lengths; uniform estimates
certify occupancy (representation of a join by a generic cut) also for that purpose.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stack

open Filter Topology
open scoped Ac

variable {I : Type} {X : I → Type} {E : Type*} {U : UFrame I}
variable [GenericKit.{0}] {C : E → Ac.{0}}
  [∀ e, Abel (C e)] [∀ e, TauDepth (C e)] [∀ e, Measured (C e)] [∀ e, LengthComplete (C e)]

/-- Widths bounded below; we work with positive representatives at all indices. -/
structure Gauge (U : UFrame I) where
  w : I → ℝ
  pos (i) : 0 < w i
  thick : ∃ b > 0, ∀ᶠ i in U.f, b ≤ w i

def Gauge.mul (g : Gauge U) (c : ℝ) (hc : 0 < c) : Gauge U where
  w i := g.w i * c
  pos i := mul_pos (g.pos i) hc
  thick := by
    obtain ⟨b, hb, hg⟩ := g.thick
    exact ⟨b * c, mul_pos hb hc, hg.mono fun _ hi => mul_le_mul_of_nonneg_right hi hc.le⟩

def Gauge.long (g : Gauge U) {c : ℝ} (hc : 1 ≤ c) := g.mul c (zero_lt_one.trans_le hc)

/-- One set of allowed sites at each tier and year. -/
abbrev Ticket (X : I → Type) := ℕ → Set (Σ i, X i)

abbrev Picks (X : I → Type) := ∀ i, Finset (X i)

/-- The array system simultaneously at all scalar evaluations e. -/
structure Notebook (C : E → Ac.{0}) [∀ e, Abel (C e)] [∀ e, TauDepth (C e)]
    [∀ e, Measured (C e)] [∀ e, LengthComplete (C e)] (X : I → Type) where
  mass : I → ℝ
  unit : I → ℝ
  mass_pos (i) : 0 < mass i
  unit_pos (i) : 0 < unit i
  bundle (i : I) (e : E) : FB (C e)
  cut (i) (e) : X i → Sb (gen _ (bundle i e))

namespace Notebook

open CategoryTheory.Langlands

variable (N : Notebook C X)

abbrev Pages := ∀ i e, Sb (gen _ (N.bundle i e))

abbrev arrays (U : UFrame I) := rolls (X := X) U N.mass N.unit

def bid (a : Picks X) (i : I) (e : E) (w : ℝ) :=
  (a i).sup fun x => genRed w (N.cut i e x)

/-- Prefix of the bid taken at the longer width. -/
def stub (a : Picks X) (g : Gauge U) {c : ℝ} (hc : 1 ≤ c) (i) (e) :=
  (up _ (show g.w i ≤ g.w i * c from le_mul_of_one_le_right (g.pos i).le hc)).pull
    (N.bid a i e (g.w i * c))

def scale (g : Gauge U) (i) := g.w i * N.unit i

lemma scale_pos (g : Gauge U) (i) : 0 < N.scale g i :=
  mul_pos (g.pos i) (N.unit_pos i)

def Covers (t : Gauge U → Ticket X) (K : N.Pages) : Prop :=
  ∀ g a, a ∈ N.arrays U (t g) → ∀ ε > 0,
    ∀ᶠ i in U.f, ∀ e,
      gap (N.bid a i e (g.w i)) (genRed _ (K i e)) / N.scale g i ≤ ε

def Size (U : UFrame I) (K : N.Pages) (r : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ i in U.f, ∀ e, |rk (K i e) / N.unit i - r| ≤ ε

/-- Represents the join of array bids (take all widths, clipping to the window in view).

* At any width, bounded below but possibly growing, every array bid has negligible
  gap into the representative.
* Conversely the representative itself is approximated by one clipped longer array bid.

As the generic cut is shared through all widths, this certifies saturation literally
through all those windows by the array prescription. The natural ticket for a point
jet of order q at width w uses tests at depth w/q. -/
structure Occupied (t : Gauge U → Ticket X) (K : N.Pages) (r : ℝ) : Prop where
  size : N.Size U K r
  covers : N.Covers t K
  attains (g : Gauge U) (ε : ℝ) : 0 < ε →
    ∃ c, ∃ hc : 1 ≤ c, ∃ a ∈ N.arrays U (t (g.long hc)),
      ∀ᶠ i in U.f, ∀ e,
        rdist (N.stub a g hc i e) (genRed _ (K i e)) / N.scale g i ≤ ε

def cap (e : I → E) : Capsule (fun i => C (e i)) X where
  mass := N.mass
  unit := N.unit
  mass_pos := N.mass_pos
  unit_pos := N.unit_pos
  bundle i := N.bundle i (e i)
  cut i := N.cut i (e i)

/-- Normalized bid, taking height `g × d` (normalization on base width `g`). -/
def amount (g : Gauge U) (a : Picks X) (d : ℝ) (i) (e) :=
  rk (N.bid a i e (g.w i * d)) / N.scale g i

end Notebook
end OAI.NumberTheory.Langlands.LatticeModifications.Stack
