module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.LgSpec
public import OAI.NumberTheory.Transcendence.Modularity.LLC.CGalPat
public import OAI.NumberTheory.Transcendence.Modularity.LLC.EMazur

/-!
# Weight two packet compatibility specification

Strengthening by realization on parabolic cohomology and Mazur property.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Modularity

open Nat (Primes)
open LLC

class DelPar : Prop where
  exists_pair (p : Primes) :
    ∃ rho, ∃ P : GalPat p, Attached₂ p rho ∧ P.Supports rho ∧ HasMazur p P.mod

theorem DelTwo.assemblyStep [DelPar] : DelTwo := by
  constructor
  intro p
  obtain ⟨rho, _, h, -⟩ := DelPar.exists_pair p
  exact ⟨rho,h⟩

end OAI.NumberTheory.Transcendence.Modularity
