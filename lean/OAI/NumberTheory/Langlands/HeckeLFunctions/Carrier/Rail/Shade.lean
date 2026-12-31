module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier.Rail.Recall
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.Umbra
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.Sharp

/-! Wire height is exactly detector pool Umbra. -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier.Rail

open FundamentalCurve Forms Scope Shadow Pairing Axes
open scoped Ac
attribute [local instance low] InnerProductSpace.complexToReal

variable {C : Ac.{0}} [Tensor C] {S : Scope C} {n : ℕ}
  {k : Type} [Field k] [Points k] [Points.HeightAPI k]
variable {T : Scope C} {U : Studio T k} {V : U.Venue S n} {v : V.Valid}
  {a : v.hall.Action} {m : Metering U.K}

theorem shade (r : Rail (v.colors a) m)
    (p : r.plane.Valid) (s : System r.plane.disks) (im : m.Imprints)
    (sharp : a.axes.Sharp m) (t) :
    a.axes.umbra m t = r.plane.height t := by
  have anchors (b : a.axes.Actor) : Nonempty (a.axes.Anchor m b.act) := by
    obtain ⟨q, _⟩ := sharp b.act b.rat b.good b.tracks
    exact ⟨q⟩
  let seat (b : a.axes.Actor) : a.axes.Seat m := ⟨_, _, b.rat, b.good, b.tracks, (anchors b).some⟩
  apply le_antisymm
  · refine r.estimate p im s (fun b => ⟨(anchors b).some, fun h => umbra_le (seat b) h⟩)
  · have : Nonempty (a.axes.Seat m) := ⟨seat (r.has_actor p s).some⟩
    exact le_umbra fun b _ _ h => r.actor_bound p s im
      ⟨_, _, b.rat, b.many, b.track⟩ b.anchor h t

end OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier.Rail
