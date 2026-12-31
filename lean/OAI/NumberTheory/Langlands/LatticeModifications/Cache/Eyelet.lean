module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Friendly
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge.Oar

/-!
# Eyelets for attaching the effective coefficient

The leased vertex of a hot X seed is literally the loaded moon, with an
auxiliary wire in the same bench thread.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache

open _root_.CategoryTheory DG PIT Supply Emission Filter Bench
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
variable [Serre.Available.{0}]

namespace Perch

variable (h : Perch x U F G m)

/-- X component of a stationary-packet drive. -/
abbrev tread {v w : h.seed} (e : h.Edge v w) (p : h.tX.Packet) :
    MX (x.machine m) (Trolley.wx h v p) (Trolley.wx h w p) :=
  (e.shoot.mx.wl h.billX.stamp.batch).wr p.val.box

/-- Annual oar fixing X seed bank in the frame. -/
def Still (k : h.hedgeY.Oar) : Prop :=
  ∀ᶠ i in U.f, ((x.machine m).bench i).S.Agree (h.hedgeX.region i) (k.m i) 1

end Perch

namespace Trolley

variable {h : Perch x U F G m} {M : Type} {t : Trolley h M}

abbrev star (mo : t.Eligible) : h.billY.seeds.Obj :=
  (⟨t.sat, mo.usage, mo.width, (tUnit h.hedgeY.thread).2⟩, 0)

lemma payload_bound (v p) (hv : t.HereY v p) :
    ∃ c, ∀ᶠ i in U.f, ((x.machine m).bench i).rank ((x.machine m).value (wx h v p) i) ≤ c := by
  obtain ⟨c,e⟩ := hv.bound
  change ∀ᶠ i in U.f, ((x.machine m).bench i).rank
    (tUnit _ ⊗ₒ (x.machine m).value (wx h v p) i) ≤ c at e
  refine ⟨c,e.mono ?_⟩
  intro i
  rw [Bench.rank_tensor, Bench.rank_unit, one_mul]
  exact id

namespace Friendly

variable [GeneralizedBooleanAlgebra M]
    {n : Nick M h.X h.Y} {p : h.tX.Packet}
    (f : t.Friendly n p)

abbrev cord (v) (hv : t.HotX v p) : h.hedgeY.thread :=
  ⟨(x.machine m).value (wx h v p), payload_bound v p (f.lease v hv).here⟩

lemma loaded (mo : t.Eligible) (v) (hv : t.HotX v p) :
    Hedge.loaded (star mo) (f.cord v hv) = t.inY v p (f.lease v hv).here := rfl

/-- Annual arrow rolled out of a stationary-packet drive. -/
abbrev weft {v w} (hv : t.HotX v p) (hw : t.HotX w p) (e : h.Edge v w) :
    Thread.Arr (f.cord v hv) (f.cord w hw) :=
  fun i => (h.tread e p).fire i ((x.viewer m).mask i)

end Friendly
end Trolley

end OAI.NumberTheory.Langlands.LatticeModifications.Cache
