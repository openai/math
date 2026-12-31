module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Genre
public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Stamp.Engrave
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Bonfire.TableConcrete
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.BonfireClosure
import OAI.NumberTheory.Langlands.AG.Concrete.BlowupClosure

/-!
# Crossing mixed word: both polarizations, full incidence cycle

As in `PressureRoots.Gazette.TableGazette`.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open Wall
open scoped AG.Concrete Concrete

theorem Stamp.itemized {n : ℕ} (basis : Backdrop w n) (crossing : ¬ w.Ordinary)
    (d : Stamp w) (hi : n ≤ d.floor) :
    (∃ o : d.rattle.Spark d.A, o.Valid) ∧
    (∀ o : d.rattle.Spark d.A, o.Valid → Nonempty (d.rattle.Bonfire o)) ∧
    ∀ {o : d.rattle.Spark d.A} (b : d.rattle.Bonfire o),
      b.Itemized w.left (w.half w.rear true) w.volume w.globe.trace
        (fun X hx => d.column b.f.toHdr X hx d.book) := by
  have := Closure.bonfireAPI (l.roster w.Slot)
  obtain ⟨e,_⟩ := basis.epoch d hi
  refine ⟨d.spark, BonfireAPI.exists_bonfire _ _ e.body, ?_⟩
  intro o b
  exact Wall.Shape.Rattle.Bonfire.itemized b.speed {
    hot := by
      obtain ⟨i, h⟩ := not_forall.mp (mt d.cool_iff.mp crossing)
      cases g : (d.rattle.tip i).info with
      | none => exact (h g).elim
      | some a => exact ⟨⟨i, a, g⟩⟩
    rankOne := w.rankOne _
    balance := basis.average.toBalanced
    body := e.body
    engraving _ _ _ roll := Stamp.engraving basis d hi b.ok roll }

end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
