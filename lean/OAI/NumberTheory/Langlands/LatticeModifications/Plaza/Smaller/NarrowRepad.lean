module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Smaller
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Quilt
import OAI.NumberTheory.Langlands.LatticeModifications.Inner

/-!
# Repadding a deployment

Companion to `Smaller` for vertical paths.
With Quilt and at a ticket, given
another ranked pad for that deployment with
same tempo and palette possibly narrowed:
we can get a ticket there too.
And even when we haven't asked for freshness of the pad name,
we can do so via a bridging appointment ticket:
that gives us two consecutive repadding steps as wanted
for the vertical comparisons.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

set_option autoImplicit false

open ArithmeticIntersections Arith Supply Solo Wall Moray Dais Single

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}

namespace Smaller

variable [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}] [DG.Db.Law]
  {q : Topic W} {D : Daylight S} {r : Reservoir} {C : Worth.Patch S}
  {s : Salon q.g} {a : ℚ}
  {I : Type} {U : UFrame I} {i : q.Pad U} {R : q.Recipe i}

variable (quilt : Quilt W r D)
include quilt

theorem pad_step (t : q.Ticketed D r C i R) (w : q.Window D r s a)
    {j : q.Pad U} (b : (q.station s a i R).Border j) (hj : q.Rank j) :
    ∃ R', q.Ticketed D r C j R' := by
  obtain ⟨R', h⟩ := quilt.serves (t.serves w) b ((q.apt_iff_rank _).2 hj)
  exact ⟨R', Topic.ticketed_of_serves t.license.safe h⟩

/-- Intermediate pad with fresh name (and ticket),
thus a two-step path available for going from `i` to `j`.
In particular if `j` ranked we can now get a ticket there by `pad_step`.
Or if we *already* have a ticket at `j` we can use this two-step path
with that very endpoint. -/
theorem via_fresh (t : q.Ticketed D r C i R) (w : q.Window D r s a)
    {j : q.Pad U} (pal : j.pal ⊆ i.pal) (tempo : j.tempo = i.tempo) :
    ∃ i' R', q.Ticketed D r C i' R' ∧
      (q.station s a i R).Border i' ∧
      (q.station s a i' R').Border j := by
  let n := max i.name j.name + 1
  obtain ⟨fav, rep⟩ := repadding t w
  obtain ⟨m, hi'⟩ := rep n i.pal fav (by rfl)
  let i' : q.Pad U := ⟨i.pal, i.tempo, n, m⟩
  have b : (q.station s a i R).Border i' :=
    ⟨show i.pal ⊆ i.pal by rfl, rfl, show n ≠ i.name by omega⟩
  obtain ⟨R', t'⟩ := pad_step quilt t w b hi'
  exact ⟨i', R', t', b, pal, tempo, show j.name ≠ n by omega⟩

end Smaller
end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
