module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Appointment
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Tally
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dinner

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

/-!
# Measuring a compact marked cycle

The charge, at fixed degree and auxiliary hyperplane decoration,
as finite-model measurement with labels (step weights).

See also `Width` (polarization coherence),
`Dial.Dial` (buying arbitrary polarized widths),
`ScaleWard` (polynomial reading).
-/

namespace Wall
open AG Filter Lab Setting Ordnance

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ : Type} [Finite σ] [Finite τ]

namespace WT
open Lamp Mint

variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    [ReelBase R] [ReelLegend R]
    {a : ℕ} {d : Dial S σ}
    {i : R.I} {j : ℕ} {e : (S.profile i).Aux → ℕ} {x : Input S i a}

namespace Plan

abbrev model (p : Plan A d i j e x) :=
  (homeStreet A d p.year.2.1 i Unit).val p.cell

/-- Sparse palette selector used for one term of the measurement. -/
def choice (p : Plan A d i j e x) (δ) (c : Set A.D.D) :=
  p.year.2.1.light i (Dye.one δ (Plaques.flood p.offer.U c))

/-- Within a chamber, activation in a more ample test is via genuine
geometric pullback, respecting the selector including on labels. -/
theorem activated (p : Plan A d i j e x) {P K t Z}
    {z : (A.alcove d).shelf.Active Z}
    (l : p.offer.House P K t (A.alcove d) z) (k) :
    ∃ h : p.model.Arrow Z.cell,
      Turns (p.choice (k.2.val + t) (P.plaque k.1)) h ∧
      h.transplant.fee = (l k).leg.map.fee :=
  (l k).booked True.intro


end Plan
open Space
variable [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]

variable (A d i j e)

/-- The measurement, at fixed degree and auxiliary decoration. -/
def measure :
    MarkCH A.D.stepRep (S.profile i).word →ₗ[ℂ] (A.alcove d).Prices :=
  tally d ((charged R).sign A d i j e)

/-- Compact cycle statement (finite-model charge). -/
structure Compact : Prop where
  /-- There are arbitrarily high testing rigs. -/
  cofinal : (atTop : Filter A.Rig).NeBot
  active : ∀ᶠ Z : A.Rig in atTop, (A.alcove d).shelf.Active Z

  /-- The operation factors through the right homological degree and PB range. -/
  grading (n : ℤ) (h : n ≠ (wordDim (S.profile i).word : ℤ) + (∑ u, e u : ℕ) - j) :
    MarkCH.grade A.D.stepRep (S.profile i).word n ≤ LinearMap.ker (measure A d i j e)
  high (u) (h : (S.profile i).dim u < e u) : measure A d i j e = 0

  /-- We can always obtain formulas. Any certified recipe works below. -/
  plans {a : ℕ} (x : Input S i a) : Nonempty (Plan A d i j e x)
  /-- Every step weight represented by a menu for this recipe. -/
  menus {a : ℕ} {x : Input S i a} (p : Plan A d i j e x) (w) :
    ∃ (P : A.D.Batch) (c : P.I → ℂ), P.step c = w ∧ p.offer.Menu P p.offer.sectors 0

  /-- At any high enough rig, can load every term (`activated`). -/
  cooks {a : ℕ} {x : Input S i a} (p : Plan A d i j e x)
      {P K v} (m : p.offer.Menu P K v) :
    ∀ᶠ Z : A.Rig in atTop, ∀ z : (A.alcove d).shelf.Active Z,
      Nonempty (p.offer.House P K v (A.alcove d) z)
  /-- Computing the charge by plates. Thus finite identities hold with
  *any* such pricing, after high enough refinement. -/
  reads {a : ℕ} {x : Input S i a} (p : Plan A d i j e x)
      {P K v} (m : p.offer.Menu P K v) (c) {k : (A.alcove d).Spot → ℂ}
      (rep : measure A d i j e (MarkCH.inject A.D.stepRep x (P.step c)) = k) :
    ∀ᶠ Z : A.Rig in atTop, ∀ {z : (A.alcove d).shelf.Active Z}
      (h : p.offer.House P K v (A.alcove d) z)
      (M : Meter ((A.alcove d).q Z)),
        k ⟨Z,z,M⟩ = Offer.plate h c M.eval

  /-- Uniform estimate on the operation, including in the weights. -/
  rate {a : ℕ} {x : Input S i a} (p : Plan A d i j e x) :
    ∃ (t : RateTag) (r K : ℝ),
      t.j = j ∧ 0 < r ∧ 0 ≤ K ∧ p.offer.Rate (A.alcove d) t r K

end WT
end Wall
end OAI.NumberTheory.Langlands.LatticeModifications
