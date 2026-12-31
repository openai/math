module
public import OAI.NumberTheory.Langlands.Reservoir.River.Boat
public import OAI.NumberTheory.Langlands.Wires.PeriodOps

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir
open scoped Ac

open LatticeModifications PIT DG Filter
variable {I D : Type} [AddCommGroup D] {R : River I} {b : R.Boat}
  {H : Hedge b.M} {eff : D → Prop}

local notation "U" => H.st.U
local notation "G" => H.grove.seeds eff

open Bench

/-- Period edge syntax.
`Anchor d` says each fiber of the edge is a through-period of depth d,
inserted as the static edge on the auxiliary wire.
This is how a loop edge encodes a width cost. -/
@[expose] def Anchor (d : ℝ) (x : (G).Obj) (e : (G).edge x x) : Prop :=
  ∃ (o : H.Open)
    (f : ∀ i, (R.bench i).Arr (x.1.1.aux i) (x.1.1.aux i))
    (hf : ∀ᶠ i in (U).f, (R.bench i).s.Supports (H.region i) (f i)),
    (∀ᶠ i in (U).f, (R.P i).W.Period (f i) d) ∧
    e = o.static eff x.1 x.1 rfl f hf x.2

lemma anchor_load (o : H.Open) {d : ℝ} (x : (G).Obj) (a : H.thread)
    (f : Thread.Arr a a) (h : ∀ᶠ i in (U).f, (R.P i).W.Period (f i) d)
    (hf : Thread.Supported H.region f) :
    Anchor d (Hedge.loaded x a) (o.load x a a f hf) := by
  refine ⟨o, (fun i => (R.bench i).A.wl (x.1.1.aux i) (f i)), ?_, ?_, rfl⟩
  · exact hf.mono fun _ hi => hi.wl _
  · exact h.mono fun i hi => hi.wl (R.P i).R _

lemma anchor_cast (k : H.Oar) (x : (G).Obj) (d : ℝ) (a : H.thread) :
    ∃ f : Thread.Arr a a,
      (∀ᶠ i in (U).f, (R.P i).W.Period (f i) d) ∧
      Anchor d (Hedge.loaded x a) (k.edge x a a f) := by
  choose f hf using fun i => (R.P i).W.exists_period (a.1 i) d
  refine ⟨f, .of_forall hf, anchor_load k.clear x a _ ?_ (k.secure f)⟩
  exact .of_forall fun i => (hf i).move (R.P i).R _

end OAI.NumberTheory.Langlands.Reservoir
