module

public import OAI.NumberTheory.Langlands.HasBound
public import OAI.NumberTheory.Langlands.BTDefs
import OAI.NumberTheory.Langlands.BTMetric

/-!
# Bounded BT families
-/

public section

namespace OAI.NumberTheory.Langlands.HasBound

variable {Ω X : Type*}

theorem afterLip [MetricSpace X] {Y : Type*} [MetricSpace Y]
    {x : Ω → X} (hx : HasBound x) {f : X → Y} {C} (hf : LipschitzWith C f) :
    HasBound (fun s ↦ f (x s)) :=
  .of_mem (hf.isBounded_image hx) (fun s ↦ ⟨_, ⟨s, rfl⟩, rfl⟩)

variable [Lattice X] [Ranked X] [BT X] [MetricSpace X] [BTMetric X]
  {x y : Ω → X}

theorem btRank (hx : HasBound x) : HasBound (fun s ↦ rk (x s)) :=
  hx.afterLip BTMetric.lipschitz_rk

theorem btSup (hx : HasBound x) (hy : HasBound y) : HasBound (fun s ↦ x s ⊔ y s) :=
  (hx.prodMk hy).afterLip BTMetric.lipschitz_sup

theorem btInf (hx : HasBound x) (hy : HasBound y) : HasBound (fun s ↦ x s ⊓ y s) :=
  (hx.prodMk hy).afterLip BTMetric.lipschitz_inf

theorem btShift (hx : HasBound x) {h} (hh : HasBound h) :
    HasBound (fun s ↦ shift (x s) (h s)) :=
  (hx.prodMk hh).afterLip BTMetric.lipschitz_shift

theorem btGap (hx : HasBound x) (hy : HasBound y) : HasBound (fun s ↦ gap (x s) (y s)) :=
  hx.btRank.sub (hx.btInf hy).btRank

end OAI.NumberTheory.Langlands.HasBound
