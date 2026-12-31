module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Price
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor
public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Aura

/-!
# Affording an aperture

At the given width one needs to pay a unary fee somewhere on the
same face *and* retain width affording aperture j on the joint.
Only rational widths for these downstream uses.
-/


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open PIT Ministry Supply Custodian Filter
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S}
  {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}

open ClockData.PeakWidth

/-- Compatibility of aperture paint with unary payments. -/
structure Hue (Q : Ministry.Floor r h e) (paint : Worth.Paint S r) : Prop where
  panels : Nonempty S.clock.Panel
  dim : 0 < S.clock.totalDim
  ap (x) : ap (paint (x,0)) = 0
  band {x} : 0 ≤ x → total (paint (x,0)) = 0 ∨ s.band (total (paint (x,0)))
  left {x} : 0 ≤ x → 0 ≤ mx (paint (x,0))
  right {x} : 0 ≤ x → 0 ≤ my (paint (x,0))
  color {d x} : (wing r s d).F.supports x →
    total (paint (r.here x,0)) = S.clock.bleed (Q.color d ((wing r s d).here x))

/-- Wide aperture on a white joint. -/
structure Broad (e : Eagle s Ω) (r : PIT.Station I) (paint : Worth.Paint S r)
    (x : Qty) (j : ℝ) : Prop where
  white : r.F.White x
  pos : 0 < j
  wide : e.O.wide (paint (r.here x,j))

/-- A toll live at a white unary width. -/
structure Yaw (Q : Ministry.Floor r h e) (d : Bool) (x : Qty) (f : e.P.O.Fee) : Prop where
  white : (wing r s d).F.White x
  live : e.P.O.Live (Q.color d ((wing r s d).here x)) f

/-- Wide aperture after reserving a toll width. -/
def Fund (Q : Ministry.Floor r h e) (paint : Worth.Paint S r) (d : Bool) (f : e.P.O.Fee)
    (x : Qty) (j : ℝ) : Prop :=
  (f = 0 ∧ Broad e r paint x j) ∨
    ∃ u y, x = u + y ∧ Broad e r paint u j ∧ Yaw Q d y f

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
