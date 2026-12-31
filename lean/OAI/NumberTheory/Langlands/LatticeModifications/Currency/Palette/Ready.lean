module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Pocketlet.Shrink
public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Tax.Identity
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Latch
public import OAI.NumberTheory.Langlands.LatticeModifications.Tartan.Settling
import OAI.NumberTheory.Langlands.LatticeModifications.Currency.CoreAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.BatchLifts

/-!
# Goodness and settlement via custom gauges
-/

public section

set_option autoImplicit false
namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency.Palette

open MeasureTheory Pair Tartan
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {S E : Ac.{0}} [Tensor S] [Abel S] [Measured S] [Abel E] [Measured E]
  [TensorMeasured S]
  {F : AF S E} {A : Active F} {T : Store.{0}} {d : Stored T A} {r : T.Region}
  {Z : Type} [TopologicalSpace Z] [MeasurableSpace Z] [T1Space Z]
  {μ : Measure Z} [IsFiniteMeasureOnCompacts μ]
  {bank : Bank S}
  {x y : Venue.{0} d r} {D : Deal x.hall y.hall (Jordan μ)}
  {s : Pocketlet T r}
  {X : Mint.{0,0} (.id S) (s.shrink x)} {Y : Mint.{0,0} (.id S) (s.shrink y)}
  {a : Deal X.lodge.down Y.lodge.down (Jordan μ)}

/-- Both measurement deals are ready: in particular lifts and mesh-exhaustion.
No booth spanning requirement on these custom wires. -/
theorem ready (latch : Latch d) (duel : Duel bank A)
    (p : D.Plays bank) (meter : Metered D) (h : X.Swivels Y a (s.deal D))
    (hx : X.lodge.down.batch.Good) (hy : Y.lodge.down.batch.Good) :
    a.Good bank ∧ Settles a ∧ a.batch.Good bank ∧ Settles a.batch := by
  have g : a.Good bank := Ledger.pair_good h s.bank (s.good p.good) p.closed (by
    intro i j ω
    have sw := h.test i j ω
    erw [Tax.id_liftCut] at sw
    exact sw.symm.credit latch duel (p.valid.credit _ _ ω))
  have b : a.batch.Good bank :=
    ⟨g.toValid.batch p.closed g.left.scale.exact g.right.scale.exact p.left.shift p.right.shift,
      hx, hy, g.left_complete, g.right_complete, p.closed⟩
  have me : Metered a := by
    intro i j
    simp only [h.mass]
    exact meter _ _
  exact ⟨g, settles me g, b, settles me.batch b⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Currency.Palette
