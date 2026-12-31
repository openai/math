module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Setting.Watts
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Value
public import OAI.NumberTheory.Langlands.ULPlan.Total

/-!
# Multiplying packets at the step

For narrow lamps giving a setting (scale tends to one).
A packet bounded in **the narrow lamp** gives a thread
`wick`, the corresponding family of passive wire values.
For two such packets there is a map (on multiplication)
from the thread product in the step to the joint packet.
This is how kernels on joint packets cut out gated tests
in the step action.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stamen
open PIT Bench Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I}

/-- Scale condition. -/
def Hearth (U : UFrame I) (q : Lamps M) :=
  Tendsto (fun i => (q i).eye.scale) U.f (𝓝 1)

variable {U : UFrame I} {q : Lamps M} (h : Hearth U q)

@[instance_reducible]
def Hearth.setting : Setting U M.bench where
  H i := (q i).H
  eye i := (q i).eye
  one := h

abbrev plan (U : UFrame I) (q : Lamps M) :=
  Heart.plan U (fun i => (q i).H)

abbrev Fits (U : UFrame I) (q : Lamps M) (x : Batch M.N) :=
  (plan U q).ok (glow q x)

variable {x y : Batch M.N} (hx : Fits U q x) (hy : Fits U q y)
    (hz : Fits U q (x.mul y))
@[instance_reducible]
def wick : thread U M.bench := ⟨M.value x, by
  obtain ⟨c,hc⟩ := hx
  refine ⟨c / (1/2), ?_⟩
  filter_upwards [hc, h.setting.one.eventually_const_le (half_lt_self zero_lt_one)] with i xi wi
  exact (le_div_iff₀' (half_pos zero_lt_one)).mpr
    (((mul_le_mul_of_nonneg_right wi ((M.bench i).rank_nonneg _)).trans
      ((q i).eye.len_eval _).symm.le).trans xi)⟩

variable [Serre.Available.{0}]

/-- Meal, in Cuisine terminology. -/
abbrev dish (U : UFrame I) (q : Lamps M) (x : Batch M.N) :=
  (plan U q).totalObj (glow q x)

def peek : IsoA (dish U q x) (h.setting.see (wick h hx)) :=
  (plan U q).totalIso _ hx

end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
