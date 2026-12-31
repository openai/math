module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fax
public import OAI.NumberTheory.Langlands.LatticeModifications.Shelf.Numbered
public import OAI.NumberTheory.Langlands.Reel
public import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.Scene

/-!
# Trajectory criterion in terms of desk zip matrices

The zip matrix is used both for the approximate desk recurrence
and to specify the pair in Hasse billing. We identify the column
orders by the canonical numbering of the shelf.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open MeterTree

variable {p : Nat.Primes}

lemma Shelf.refocus_numbered {ι : Type} [Fintype ι] [DecidableEq ι]
    {s : BankSpec} (r : s.shelf ι) (Z : s.Bank (AinfQ p (Cp p))) :
    refocus (Fintype.equivFin ι).symm (r.numbered.fill Z) =
      r.fill (s.includeFrame Z) := by
  change Units.map _
    (Matrix.GeneralLinearGroup.map Witt.Frame.of (r.numbered.fill Z)) = _
  rw [Shelf.map_fill]
  exact r.reindex_fill_back _ (s.includeFrame Z)

namespace FieldSetup.Scope

open Coil BankSpec

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {l : S.Scope p} {D : ℕ} {a : S.QuakeShape} {s : Bool}
  {X : l.Plate a s} {d : S.Dial} {T : ℝ} {b : Option S.clock.Aux}
  {c : ℕ} {r : Tape c ℕ} {f : Tape c ℝ}

lemma Plate.track (hl : l.Loom D) (hd : d.Sorted p a s)
    (hv : Vapor d X.z T)
    (u : ℝ) (m : ℤ) {x : S.Bank b (FrameC p)} {Z : S.Bank b (AinfQ p (Cp p))}
    (h : Facsimile D (T * Real.exp (-u)) x ((S.spec b).includeFrame Z))
    (hz : Zip D ((S.rack b).numbered.fill Z) r f) :
    ∃ Y : ℕ → Fr p (S.Idx b),
      (∀ L, Trajectory D L m r f Y) ∧
      ∀ n, Fr.Mate (phase p D m n * (T * Real.exp (-u)))
        (X.take d u (m-n*D) x) (Y n) := by
  obtain ⟨Y, hr, hm⟩ := Plate.reel hl hd hv u m h
  refine ⟨Y, fun _ _ => ⟨_, _, (Fintype.equivFin _).symm, hz, fun n _ => ?_⟩, hm⟩
  rw [Shelf.refocus_numbered]
  exact hr n

end FieldSetup.Scope
end OAI.NumberTheory.Langlands.LatticeModifications
