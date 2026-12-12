module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.TameSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.J.TameAdapted
public import OAI.NumberTheory.Transcendence.MumfordTate.J.CoverSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.Padic.Defs
public import OAI.NumberTheory.Transcendence.Deep.Fontaine.BC
public import OAI.NumberTheory.Transcendence.MumfordTate.G.ConclusionDefs

/-!
# Local cocharacter theorem for Paper 1 §J: specification

* `jetTask` is our algorithmic input on integrality of twisted comparisons.
* `TameAlgorithm` states HT and the large-prime threshold, uniform in all
  systems meeting the conditions, with algebraic and jet data as input.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Groups Matrix Effective Deep Arith.Local

variable {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]

def JetOk (X : Sys K n) (N L : ℕ) (p : Nat.Primes) : Prop :=
  ∀ ι, ∃ e, ∀ i, BD.t e ^ N * glEntries (X.ppD p ι) i ∈ BD.jetInt p L

def jetTask (X : Sys K n) : ETask :=
  SOME N : ℕ, getE N ∧ₑ (INPUT L : ℕ, FIND b : ℕ, ∀ p : Nat.Primes, b < p.val → JetOk X N L p)

abbrev jetData : SysData := fun _ _ _ _ _ _ X => jetTask X

def JetAlgorithm (geo : GeoPred) : Prop :=
  SysReduction (sysPeriodData geo) jetData

structure TameSetup (X : Sys K n) (ρ : GK K →* GL n ZHat)
    (G : Model n) (μ : Cochar n qbar) (z : GL n qbar) : Prop where
  dr : X.IsDeRham
  torsor : X.TorsorComparison
  realizes (p g) : X.rho p g = realize ρ p g
  rep : IsRep G ρ
  adapted : Adapted X μ z
  mt : G.pts ℂ = X.mt RI.hod

class TameAlgorithm : Prop where
  ht {K : IntermediateField ℚ ℂ} [NumberField K] {n : Type} [DecidableEq n] [Fintype n]
    {X : Sys K n} {ρ G μ z} : TameSetup X ρ G μ z → HT G μ ρ
  large : Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K]
    (n : Type) [DecidableEq n] [Fintype n] [ERep n]
    (X : Sys K n) (ρ : GK K →* GL n ZHat),
    nfData K ⟶ₑ finData n ⟶ₑ
    INPUT (G : Model n) (μ : Cochar n qbar) (z : GL n qbar)
      (c : Cover G) (μ' : Cochar (Fin c.m) qbar),
    ALL (_ : TameSetup X ρ G μ z) (_ : c.Good) (_ : c.IsLift μ μ'),
    jetTask X ⟶ₑ FIND b : ℕ, ∀ p : Nat.Primes, b < p.val →
      c.Isogeny (kbar p) → HTLarge G μ ρ p ∧ Tame c μ' ρ p)

end OAI.NumberTheory.Transcendence.MumfordTate.J
