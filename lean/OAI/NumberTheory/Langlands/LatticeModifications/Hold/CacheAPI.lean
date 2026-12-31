module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Post
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Cube
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face.Graft.Point

/-!
# Holder: paying unary or binary corner targets

Both criteria use Years of the active slot Y. `Staffed` iff Grown with
some parameters. Use at Y's layout (resize givens as necessary).

`Rider`: active stamp and tester. `Ready`: canonical marker and unit
normalization and a rank-one tester grain.

`Sun`: sky, functor, valuation to the price category.
`Ector`: actual realization premise.
`Slab`: unit-pay lower bound on single-mask cuisine cuts.
`Post`: an active seat (grain) identified at the corner with
the station measurement of a whole batch in a possibly larger station.
`Post.Pays`: given calibrated data, budget, and those two premises,
obtain the `Sky.Relates` certificate.

Whole-batch identification:
* Unary: directly stamped plate.
* Binary: from active grain with static batch as spectator, to joint batch
via cube. `d = true` when static goes last.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory Emission Supply PIT Cuisine Flight
open scoped Ac Topology

namespace Hold

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {m : S.Records} {Y : Face}
variable [Serre.Available.{0}]
variable (c : Rider x U m Y)
open Cache.Freight

def unary (v : c.V) (b : ℝ) : Post c where
  Z := Y
  width := c.width v
  mass := b
  a := c.base v
  seat := v
  route := aid _

def binary (Z : Face) (d : Bool) (P : Batch c.M.N) (w : Qty) (a : ℝ)
    (v : c.V) (b : ℝ) : Post c where
  Z := Z
  width := w + c.width v
  mass := a * b
  a := joint d P (c.base v)
  seat := load P v
  route := mealMap U c.p (cube d P c.t.batch v c.y.box)

end Hold

namespace Hold

class API : Prop where
  single [Serre.Available.{0}]
    {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {m : S.Records} {Y : Face} {c : Rider x U m Y}
    (ready : c.Ready)
    {v b} (here : c.Here v) (rank : Ranks U v b) :
    (unary c v b).Pays
  double [Serre.Available.{0}]
    {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {m : S.Records} {X Y Z : Face} {c : Rider x U m Y}
    (ready : c.Ready) (e : Estate x U m X Y Z) (d : Bool)
    {P w y a} (static : Wave x U m X P w y a)
    {v b} (here : c.Here v) (rank : Ranks U v b) :
    (binary c Z d P w a v b).Pays

end Hold

end OAI.NumberTheory.Langlands.LatticeModifications
