module

import OAI.NumberTheory.Langlands.ConcreteBasic
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low.Mirror
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Sharp

/-!
# Sharp depths transported by the window isomorphism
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

variable {a' b' : Profile G} {p : Nat.Primes} {σ : P.Eval p → G}
local notation:max "ϖ" => P.place p

namespace Mirror

variable (r : Mirror l i a b a' b')
include r


variable [LengthComplete R.G]

theorem shallow (h : l.ValidAt p σ) (dep : t.Depth) (le : u ≤ v)
    {j : Box L} (fit : b' ≤ j.profile) :
    (ϖ).VanishesTo ((S).grad p u v a b) (j.lowerDepth p (v-u)) ∧
    (ϖ).CapturesLoss ((S).grad p u v a b) (j.upperDepth p (v-u)) := by
  have d := r.slots.valid
  have sq := d.grad_gres h.mem (r.big u) (r.small u) r.left r.right le
  obtain ⟨van,cap⟩ := Beam.shallow r.slots h.mem (r.small u) le fit h.tape dep
  refine ⟨van.of_mono (fun x y => (r.red_iso v x y h).monic) sq, ?_⟩
  have e (x y) : (ϖ).kerDeg x y ((S).grad p u v a b) =
      (ϖ).kerDeg x y ((S).grad p u v a' b') := by
    have k := congrArg Mor.ker (congrArg ((ϖ).reduce x y).map sq)
    rw [AF.map_seq, AF.map_seq, Mor.ker_seq, (r.red_iso v x y h).monic.ker, Mor.pull_bot,
      Mor.ker_seq] at k
    rw [Place.kerDeg, Place.kerDeg, ← R.deg_push_of_monic (r.red_iso u x y h).monic, k,
      (r.red_iso u x y h).epic.push_pull]
  rw [Place.CapturesLoss, e, cap]
  exact (d.deg_grade_sub (r.small u) le).trans
    ((congrArg (_ * ·) r.moment.symm).trans (d.deg_grade_sub (r.big u) le).symm)

end Mirror

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low
