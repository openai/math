module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.DepthCost
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Ambient
public import OAI.NumberTheory.Langlands.FundamentalCurve.Slots.Grade
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.DepthAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.ValidAt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Sharp

/-!
# Depth of radix on a slot grade
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low

open ArithmeticIntersections Arith Filter Topology TimeGroup
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {i : Box L} {f a b : Profile G} {u v : ℝ}

local notation:max "S" => l.slots

variable {p : Nat.Primes} {σ : P.Eval p → G}
local notation:max "ϖ" => P.place p

namespace Beam

variable (s : l.HasSlots)
include s


variable (hp : p ∈ t.uses) (k : l.slots.GOK u a b) (le : u ≤ v)

include hp k le

theorem iso : (R.η.map ((S).grad p u v a b)).IsIso := by
  have d := s.valid.toValid
  apply Measured.faithful.isIso_iff.mpr
  have e := Measured.len.rk_monic (R.exact.map_monic (d.grad_monic hp k le))
  exact ⟨e, e.trans ((d.rk_grade k).trans (d.rk_grade (d.gmono k le)).symm)⟩

theorem shallow (fit : b ≤ i.profile) (ht : t.Valid) (dep : t.Depth) :
    (ϖ).VanishesTo ((S).grad p u v a b) (i.lowerDepth p (v-u)) ∧
    (ϖ).CapturesLoss ((S).grad p u v a b) (i.upperDepth p (v-u)) := by
  have d := s.valid
  have K := d.gmono k le
  have m := (d.boxMap_rad i hp k.right fit le).symm
  have n := d.grad_inc hp k le
  constructor
  · exact ((ht.lower i hp le).of_epi (d.boxMap_epic i k.right fit) m).of_mono
      (fun x y => ((ϖ).short_reduce x y (d.inc_short K)).monic) n
  have big := (d.sharp hp k.right le).generic
  have pos := i.upperDepth_nonneg p (sub_nonneg.mpr le)
  exact ((ϖ).tailLE_mono big (iso s hp k le) (d.inc_short K).monic (d.inc_short k).exact n)
    |>.capturesLoss (((ϖ).tailLE_epi (ht.sharp i hp le).generic big
      (d.boxMap_epic i K.right fit) m).capturesLoss (dep.capture hp i le) pos) pos


end Beam

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low
