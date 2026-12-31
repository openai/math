module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Literal
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Peers
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Duty

/-!
# Routes to ordinary readings

Bundles syntax for a Peer switch (equal width) followed by a Literal
repacking. It is not required to use that Peer step: there are also
direct Literal readings (e.g., if a witness `StepEye` is given).

Also here: colength along either kind of reading.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}

open Tide

set_option autoImplicit false

variable [Serre.Available.{0}]

section

variable [Db.Law] {F : Face} {c : Seal.Mode} {a : (f.bare U F m c).Scope}

structure Pass (x : StarFinder f U F m c) (i : a.Eye) where
  target : a.Eye
  same : i.w = target.w
  peer : x.Peers i target
  literal : Literal target

variable {x : StarFinder f U F m c} {i : a.Eye} (p : Pass x i)

abbrev Pass.endpoint := p.literal.endpoint
lemma Pass.fare : p.endpoint.fare = i.w := p.literal.fare.trans p.same.symm

end

lemma ReadThrough.colength {e : Echo U f.W}
    {X X' Y Y' : f.A U}
    {α : IsoA (f.see U X) (f.see U X')} {β : IsoA (f.see U Y) (f.see U Y')}
    {p : Sb (X ⊗ₒ Y)} {q : Sb (X' ⊗ₒ Y')}
    (r : ReadThrough e α β p q) : len _ p.quot = len _ q.quot := by
  obtain ⟨_, h, k⟩ := r
  have s := f.scales_see U
  exact (Paints.quot (i := e.A.wrIso α Y) s s h).trans
    (Paints.quot (i := e.A.wlIso X' β) s s k)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
