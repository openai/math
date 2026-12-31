module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster.Player.Plates
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Scale.Balance
import OAI.NumberTheory.Langlands.Sb.SbPair

/-!
# Balance for the roster
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections Arith
open scoped Ac
open Filter Topology

namespace Roster

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {ι : Type} [Fintype ι]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {r : Roster P L G ι} {B B' : Box L} {w : ℝ} {C : R.Bundle} {Y : C.Cut}

namespace Player

open CategoryTheory.Langlands

variable (h : r.Player C Y)
include h

local notation "S₀" => r.S B w
local notation "T" => C.tensor (r.S B w)
local notation "col" => AF.sub (tLeft C.gen)
local notation "cyl" => AF.sub (tRight (Bundle.gen (r.S B w)))
local notation "J" => r.arrayJet B w C Y

omit h in
def pulse (_ : r.Player C Y) (B) (w) :
    Scale (r.S B w).Cut (C.tensor (r.S B w)).Cut :=
  ⟨Ranked.subrank _, Ranked.subrank _, col,
    (tLeft_exact _).sub_sup, (tLeft_exact _).sub_inf, rk Y⟩

lemma pulse_pot (X : (T).Cut) (a) :
    (h.pulse B w).pot X a = rk (X ⊓ col a) - rk Y * rk a := rfl

lemma flat (z : TimeGroup G) : (h.pulse B w).Flat (cyl (h.model z)) := by
  intro a b
  rw [h.pulse_pot, h.pulse_pot, Sb.rk_cyl_inf, Sb.rk_cyl_inf, h.model_rank, sub_self, sub_self]

variable [LengthComplete R.G]

private lemma bounds {ε : ℝ} (he : 0 < ε) :
    (h.pulse B w).Bound J ⊥ ⊤ ((rk (⊤ : (S₀).Cut) - rk (⊥ : (S₀).Cut)) * ε) := by
  refine h.refine_plates (fun a b => (h.pulse B w).Bound J a b ((rk b - rk a) * ε)) ?_ ?_ ?_
  · intro a _ c l u
    rw [u.antisymm l, sub_self, sub_self, zero_mul]
  · intro a b c _ _ _ l l' x y
    rw [show rk c - rk a = rk b - rk a + (rk c - rk b) by ring, add_mul]
    exact x.add l l' y
  · intro _ z
    refine ⟨_, univ_mem, .univ, ε, he, fun _ _ _ _ _ step =>
      (h.pulse B w).bound_gap (h.flat z) ?_⟩
    exact ((h.pulse B w).r.gap_le_dist ..).trans step.dist

lemma balance (a : (S₀).Cut) : rk (J ⊓ col a) ≤ rk Y * rk a := by
  have k : Tendsto (fun ε : ℝ => (rk (⊤ : (S₀).Cut) - rk (⊥ : (S₀).Cut)) * ε)
      (𝓝[>] 0) (𝓝 0) := by
    conv_rhs => rw [← mul_zero (rk (⊤ : (S₀).Cut) - rk (⊥ : (S₀).Cut))]
    exact tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.const_mul _)
  have e := ge_of_tendsto k (eventually_mem_nhdsWithin.mono fun ε he => h.bounds he a bot_le le_top)
  simpa [h.pulse_pot, AF.sub_bot] using e

lemma tight (a : (S₀).Cut) :
    (h.pulse B w).Tight J a ↔ rk (J ⊓ col a) = rk Y * rk a := by
  constructor
  · intro x
    refine (h.balance a).antisymm ?_
    simpa [h.pulse_pot, AF.sub_bot] using x ⊥
  · intro eq c
    rw [h.pulse_pot, h.pulse_pot, eq, sub_self]
    exact sub_nonpos.mpr (h.balance c)

omit h in
lemma Plate.tight {h : r.Player C Y} {a : (S₀).Cut} (x : h.Plate a) :
    (h.pulse B w).Tight J a := (h.tight a).mpr x.exact

end Player

end Roster

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
