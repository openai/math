module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Offset
public import OAI.NumberTheory.Langlands.LatticeModifications.Clean
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.ActualAPI
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Meromorphic swap map

Uniform analytic formulas (products of variable gauges and constants).
Wrappers for clean, rendering, twin, and voltage estimates.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange

open _root_.OAI.NumberTheory.Langlands.Witt

variable {n p : ℕ} {E : Type} [Fact p.Prime]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharP K p] [PerfectRing K p]

local notation "A" => WittVector p (unitBall K)
local notation "R" => Witt.Frame p K
local notation "B" => WB p K
local notation "M" => MF p K

variable {x y : Step n E} {γ α : Tag p K}
  {X Y Z Y' : Coset n E (WittVector p (unitBall K)) (Witt.Frame p K)}

variable (n E p K) in
/-- Constant gauges defining the meromorphic swap map. -/
structure SwapMap where
  front : Gauge n E M
  right : Gauge n E M
  back : Gauge n E M
  left : Gauge n E M

namespace SwapMap

variable (S : SwapMap n p E K)

def first (f g : Gauge n E M) :=
  f * S.front * f⁻¹ * g * S.right

def second (f g : Gauge n E M) :=
  g * S.back * g⁻¹ * f * S.left

structure Good (x y : Step n E) (γ α : Tag p K) (L : ℝ) : Prop where
  clean {f g b} (hf : Gauge.Clean f b) (hg : Gauge.Clean g b) :
    (S.first f g).Clean (3*b+2*L) ∧ (S.second f g).Clean (3*b+2*L)
  wraps {d : Square n E A} {X Y Z Y' f g} (hd : d.Wraps x y γ α X Y Z Y')
      (hf : x.Renders γ f X Y) (hg : y.Renders α g Y Z) :
    y.Renders α (S.first f g) X Y' ∧ x.Renders γ (S.second f g) Y' Z ∧
    y.voltage α (S.first f g) = y.voltage α g + d.offset x y γ α ∧
    x.voltage γ (S.second f g) = x.voltage γ f - d.swap.offset y x α γ
  twin {f g f' g' X Y Z b} (hf : x.Renders γ f X Y) (hg : y.Renders α g Y Z)
      (htf : x.Twin γ f f' b) (htg : y.Twin α g g' b) :
    y.Twin α (S.first f g) (S.first f' g') b ∧
    x.Twin γ (S.second f g) (S.second f' g') b

end SwapMap

class SwapAPI : Prop where
  good {n p : ℕ} {E : Type} [Fact p.Prime]
      {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
      [CharP K p] [PerfectRing K p] [IsAlgClosed K]
      (x y : Step n E) {γ α : Tag p K} {t : unitBall K} {L : ℝ}
      (hs : Separates γ α t) (hL : -Real.log ‖t‖ ≤ L) :
    ∃ S : SwapMap n p E K, S.Good x y γ α L

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange
