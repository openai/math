module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Prize
public import OAI.NumberTheory.Langlands.LatticeModifications.Fitting
import OAI.NumberTheory.Langlands.LatticeModifications.CrownDawn

/-! Availability of a Diadem and Crown for a run. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
open Wall

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} {ok : l.Quake → Prop} {c : Census}

lemma issue (min : Threshold)
    {B : Type} [Fintype B] [DecidableEq B] (g : Rise l B) (z : g.Tags)
    (std : ∀ i, (g.quake z i).Standard) (div : ∀ i, (g.quake z i).Divided) :
    ∃ D : Diadem g, D.Fits z ∧ D.Opens ∧ D.High min := by
  obtain ⟨b, fits, op, _⟩ := Rise.issue_signet z std div
  let height := fun s => min (g.shape s)
  exact ⟨⟨b, Finset.univ.sup height⟩, fits, op, fun s => Finset.le_sup (f := height) (by simp)⟩

lemma files (hc : c.Basic) (div : ∀ q, ok q → q.Divided) :
    Files l ok c := by
  intro _ _ _ g z _ std hz
  obtain ⟨D, fit, op, high⟩ := issue c.min g z std (fun i => div _ (hz i))
  obtain ⟨k,hk⟩ := hc.issue D op high
  exact ⟨D,k,hk,fit⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
