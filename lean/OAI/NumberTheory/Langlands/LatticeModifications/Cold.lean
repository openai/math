module

public import OAI.NumberTheory.Langlands.LatticeModifications.SeedPatch.Patch
public import OAI.NumberTheory.Langlands.LatticeModifications.CampusConcert
public import OAI.NumberTheory.Langlands.Mills
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Pays
public import OAI.CategoryTheory.Langlands.Reduction

/-!
# Separation by negative prices

Request in the small-order lower bound. Cf. P4 `rates:block`. We only
use visibility for **one target at a time**, allowing simple telescoping.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open FieldSetup Rates Real

namespace Micro

/-- Cube side used in deciding which competitors to charge.
Smaller than a seed tile; larger than finest worker blur. -/
def coldSide (m : Micro) := exp (-(m.lg ^ (6.15 : ℝ)))

/-- Maximum charge claimed at the target. -/
def coldFee (m : Micro) (u : ℝ) := u * m.lg ^ (-50000 : ℝ)

/-- Payment tolerance per unit mass. -/
def coldTol (m : Micro) (u : ℝ) := u * exp (-(m.lg ^ 100))

end Micro

namespace Vox

open CategoryTheory.Langlands

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable (D : Vox R p C)
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {l : S.Scope p} {q : l.Quake} {s : Bool}

open scoped Classical

/-- At this width, a bank of worker leaves can charge the foreign tiles
at least `H` while preserving any one target.

Array tag `slot` chooses a patch (not a gallery index); g chooses an offset.
`bank` intended scanner-free.
-/
def Cold [SemTensor C]
    (x : Chip) (m : Micro) (bank : Finset m.Leaf)
    {τ : Type} (P : τ → SeedPatch q s)
    (t : S.clock.Color) (u : ℝ) (v : S.clock.Osc → ℝ) (H : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (_ : Fintype.card ι ≤ exp (m.lg ^ 20))
    (y : ι → q.Pair) (slot : ι → τ) (g : ι → Offset S.n F)
    (_ : ∀ i, g i ∈ (P (slot i)).mask ∧
               (y i).label = (P (slot i)).root.addr (g i) ∧
               y i ∈ (P (slot i)).root.shell (u • v))
    (a : ι),
    let lot := (m.leafTail 0) ^ bank.card
    Pays H
      (fun i => genRed H (D.weave.tuck
        (fun j => D.leaf x (((y i).site s).songs t m j) 0) bank))
      lot
      (fun i => if slot a = slot i ∧ (g a)⁻¹ * g i ∈ S.chart.cube m.coldSide then 0 else H)
      (fun i => if i = a then m.coldFee u else H)
      (lot * m.coldTol u)

end Vox

end OAI.NumberTheory.Langlands.LatticeModifications
