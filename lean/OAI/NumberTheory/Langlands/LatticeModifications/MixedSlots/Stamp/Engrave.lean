module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Register
public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Polar
public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Match
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Roll.Engraving
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cask

/-!
# A reading on incidence

Same as for homogeneous Plug (also use the general rattle Flash and Bonfire APIs).
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open Wall AG
open scoped Flume

variable [Flume] {n : ℕ}

namespace Stamp

/-- At any approved flame header of this stamp,
on any rig sufficiently high relative to the chosen roll,
get the same reading on incidence as in homogeneous Plug. -/
theorem engraving (basis : Backdrop w n)
    (d : Stamp w) (hi : n ≤ d.floor)
    {f : d.rattle.Flame d.A} (ok : f.Ok)
    {B} {m k} {y : d.rattle.Roll d.A f.M B m k} (roll : y.Fair f)
    (X : d.Rig) (hx : f.On X.cell) (level : m ≤ X.O.level) :
    y.Engraving w.left (w.half w.rear true) w.volume w.globe.trace X
      (d.column f.toHdr X hx d.book) := by
  obtain ⟨e,eq⟩ := basis.epoch d hi
  have dg := d.degree f.toHdr X hx e
  rw [eq] at dg
  refine y.engraving _ _ _ (basis.forge d hi) _ basis.average.toBalanced X _ rfl dg ?_ ?_
  · obtain ⟨b,c,_⟩ := hx.spool y.one_le level
    exact ⟨b, by rw [c]; rfl⟩
  · rw [← d.rear_width]
    obtain ⟨L,q,h⟩ := roll.dual_price ok.valid.toValid e.body w.left w.right
    exact ⟨L, q, h _ hx⟩

end Stamp
end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
