module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Operating
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Still.Engaged.Engagement
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Civil
public import OAI.NumberTheory.Langlands.LatticeModifications.ChartKit
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Still.Engaged.Arrival

/-!
# From engagement to operating settings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open CategoryTheory.Langlands

open Filter Supply Costume Emission Lander Custodian
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {t : Terrain l y}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {σ : Script} {P : Plate l E σ}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}
  {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}

variable [LocalCore C] [SemTensor C] [TailTensor C]

namespace Still

variable {a : Still x U t} {H : Fleet R p} {Pch : Legend.Patch l}
  {dim : Finset ℕ → ℝ → ℝ}
  {v : s.Stays t.venue} {f g : Face}
  {lit : a.shot.run.Lit} {k : PIT.Dials I}

namespace Engaged
variable (j : a.Engaged H Pch dim e f g)
include j

lemma scaled (c : P.win.Civil) :
    (a.floor H v e lit g k).Scaled where
  width := j.width
  exact_width i := j.wages.ground.width i
  zero i _ m := (c.civil j.booked.pos (j.booked.high i)).zero m
  add i _ _ n m := (c.civil j.booked.pos (j.booked.high i)).add n m
  sleeve i := j.wages.ground.sleeve i

lemma operating [Dust.ChartKit] (c : P.win.Civil) (gt : Gates (a.wheel g k)) :
    (a.floor H v e lit g k).Operating where
  basic := j.basic
  scaled := j.scaled c
  slots := j.slots
  covers := j.covers
  gates := gt
  stock := j.stock gt
  coupled := j.coupled gt
  wingAboard := j.wing_aboard gt

end Engaged
end Still
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
