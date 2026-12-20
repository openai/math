module

public import OAI.NumberTheory.ShaFiniteness.Twist.Defs
public import OAI.NumberTheory.ShaFiniteness.Base
public import OAI.NumberTheory.RankCircuits.EC.Disk
public import OAI.NumberTheory.RankCircuits.Place.API

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Seed
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Real Module Filter

/-- Input hypotheses shared by both requests. -/
structure Input (E : Geo) (S : Finset Nat.Primes) (u : Param)
    (p : Nat.Primes) (M : ℕ) (T : Twist E) : Prop where
  clean : p ∉ S
  low : u.P ≤ log p.val
  high : log p.val ≤ 2 * u.P
  ple : p.val ≤ M
  logM : log M ≤ u.P ^ 103
  killed : T.Killed M
  hard : T.Hard (u.P ^ (10 * Param.B))

/-- Shared output properties (the period hypothesis will even be
available for ordinary requests). -/
structure Fine (E : Geo) (S : Finset Nat.Primes) (u : Param)
    (p : Nat.Primes) (T : Twist E)
    (K : Amb) [NumberField K] (P : Pt) : Prop where
  defined : T.Defined K P
  grid : EC.grid u.D ≤ Defined E K
  unram : Unram K p
  logdeg : log (finrank ℚ K) ≤ u.P ^ 110
  disc : rdLog K ≤ u.P ^ 900
  exc : ∀ q ∈ S, ∀ e : Pad q, localDiff K e ≤ u.L * √u.L

/-- A condition holds at a fraction at least r of embeddings. -/
def Often (K : Amb) [NumberField K] {p : Nat.Primes}
    (r : ℝ) (f : Pad p → Prop) : Prop :=
  ∃ s : Finset (FinEmb K p),
    r * finrank ℚ K ≤ s.card ∧ ∀ e, padRes K e ∈ s → f e

/-- The two prescribed reductions. -/
def Approx : Prop :=
  ∀ (E : Geo) (S : Finset Nat.Primes), (∀ q ∉ S, E.Good q) →
  ∀ᶠ u in large, ∀ (p : Nat.Primes) (M : ℕ) (T : Twist E),
    Input E S u p M T →
    -- Ordinary
    (∃ (K : Amb) (_ : NumberField K) (P : Pt),
      Fine E S u p T K P ∧
      height E P ≤ u.P ^ 2 / (u.D : ℝ)^2 ∧
      Often K (1 - (u.P ^ 200)⁻¹) (fun e : Pad p =>
        ∃ τ ∈ grid u.D, E.rho (.fin e) (P - T.ctr e - τ) < 1)) ∧
    -- Switch
    (∀ τ ∈ grid u.D, ∃ (K : Amb) (_ : NumberField K) (P : Pt),
      Fine E S u p T K P ∧
      height E P ≤ u.X ^ 20 * √u.X ∧
      Often K (u.X ^ 40)⁻¹ (fun e : Pad p => E.rho (.fin e) (P - T.ctr e) < 1) ∧
      Often K (u.X ^ 40)⁻¹ (fun e : Pad p => E.rho (.fin e) (P - T.ctr e - τ) < 1))

end OAI.NumberTheory.ShaFiniteness.Seed
