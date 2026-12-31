module

public import OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Bundle.Revival
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Rebate
public import OAI.NumberTheory.Langlands.LatticeModifications.At

/-! # Revival law for healthy counters -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Recovery

open _root_.CategoryTheory DG Lab _root_.Filter Wall
open Venue (mix mixMap PoolLeg)

variable {σ : Type} [Finite σ] {I : Type}
    {R : Roster} {S : Shape R} {Q : Counter S σ}
    {A : Scene (orthant σ)} {m : Seal.Mode}
    {U : UFrame I} (b : Bundle U Q)

structure Bundle.Intact (f : (A.sec m).C ⟶ b.mixFlat.C) (d : ℕ) : Prop where
  healthy : Q.Healthy
  crew : Venue.Crew U b.flat
  ready : ∀ᶠ i in U.f, (b.B i).Ready
  flush : ∀ᶠ i in U.f, (b.P i).Flush b.n d
  shows : A.Runs m b.mixFlat.P.price 1 f

structure Bundle.Eligible (f : (A.sec m).C ⟶ b.mixFlat.C) (d : ℕ) :
    Prop extends b.Intact f d where
  full : A.Ready
  rebate : A.Rebate m U b.B b.n b.P f

class RevivalLaw : Prop where
  revive {σ : Type} [Finite σ] {I : Type}
      {R : Roster} {S : Shape R} {Q : Counter S σ}
      {A : Scene (orthant σ)} {m : Seal.Mode}
      {U : UFrame I} {b : Bundle U Q}
      {f : (A.sec m).C ⟶ b.mixFlat.C} {d} :
      b.Eligible f d → ∃ l, b.Revival f l

end OAI.NumberTheory.Langlands.LatticeModifications.Recovery
