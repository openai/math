module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fid.Rich
public import OAI.NumberTheory.Langlands.MorMetric
public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Step
import OAI.NumberTheory.Langlands.LatticeModifications.Fid.Step
import OAI.NumberTheory.Langlands.ULPlan.Complete
import OAI.NumberTheory.Langlands.UltralimitLengthConvergence

/-!
# Coefficient quality of the step's heart
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fid

open scoped Ac
open Filter

variable [Serre.Available.{0}] {I : Type} {U : UFrame I}
    {H : I → Heart}

local notation "P" => Heart.plan U H


open Topology

/-- Rich, already complete on wires. All ranked arrows come from sequences
and are literally the rank-distance quotient. Objects by definition already
come from finite-limit-rank sequences. -/
structure FullRank (U : UFrame I) (H : I → Heart) : Prop where
  rich : Rich (Heart.step U H)
  complete : LengthComplete (Heart.step U H).C
  wire (X Y : (Heart.step U H).C) : CompleteSpace (Mor X Y)
  rank (X : (Heart.plan U H).cat) :
    Tendsto (fun i => len _ (X.rep i)) U.f (𝓝 (len _ X))
  onto (X Y : (Heart.plan U H).cat) :
    Function.Surjective ((Heart.plan U H).map X Y)
  distill (X Y : (Heart.plan U H).cat) (f g) :
    Tendsto (fun i => dist (f i) (g i)) U.f
      (𝓝 (dist ((Heart.plan U H).map X Y f) ((Heart.plan U H).map X Y g)))

theorem fullRank [U.CI] (h : ∀ i, Rich (H i)) : FullRank U H where
  rich := step h
  complete := inferInstanceAs (LengthComplete (P).cat)
  wire X Y := by
    let : LengthComplete (Heart.step U H).C := inferInstanceAs (LengthComplete (P).cat)
    infer_instance
  rank := U.ranked_transfers _
  onto := raw h
  distill X Y f g := by
    rw [Mor.dist_eq, ← (P).map_sub]
    exact (U.ranked_transfers _).rk ..


end OAI.NumberTheory.Langlands.LatticeModifications.Fid
