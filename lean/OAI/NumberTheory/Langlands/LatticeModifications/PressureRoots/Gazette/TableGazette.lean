module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Bonfire.TableConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Word.Plug
import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.PlugClosure

/-!
# Crossing word: both polarizations, full incidence cycle

Measured volume in pressure.
-/

set_option autoImplicit false
namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots

open scoped AG.Concrete Concrete

/-- In the situation of `Gazette.issue`, for any crossing word, an itemized
calculation on genuine incidence. -/
public theorem Gazette.itemized
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {w : Word l}
    {Λ : Lab S p} {min : Wall.Threshold}
    (gaz : Gazette w Λ min) (crossing : ¬ w.rise.Ordinary)
    (D : Diadem w.rise) (fit : D.Fits w.tags) (high : D.High min) (op : D.Opens) :
    (∃ o : (D.rattle op).Spark D.A, o.Valid) ∧
    (∀ o : (D.rattle op).Spark D.A, o.Valid → Nonempty ((D.rattle op).Bonfire o)) ∧
    ∀ {o : (D.rattle op).Spark D.A} (b : (D.rattle op).Bonfire o),
      b.Itemized w.lPrice w.rPrice w.volume (l.trace w.a.slots)
        (w.view (op := op) b.f.toHdr) := by
  have t := plug gaz D fit high op
  refine ⟨t.spark, t.ignite, ?_⟩
  intro o b
  obtain ⟨plug', speed⟩ := t.bonfire b
  apply Wall.Shape.Rattle.Bonfire.itemized speed
  exact {
    hot := by
      obtain ⟨i, hi⟩ := not_forall.mp crossing
      cases e : ((D.rattle op).tip i).info with
      | none => exact (hi ((D.rattle_none op i).mp e)).elim
      | some a => exact ⟨⟨i, a, e⟩⟩
    rankOne := w.rise.rankOne _
    balance := gaz.average.toBalanced
    body := (gaz.issue D fit high op).epoch.choose.body
    engraving _ k k' h := (plug'.roll h k k').2 }

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
