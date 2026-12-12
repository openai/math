module

public import OAI.NumberTheory.Transcendence.Modularity.Pat.Panel

/-!
# Mazur principle for residual panel occurrences

A single-spot level lowering theorem. All places use basic probes,
so no choices of Steinberg signs are preserved. At the lowering
place, lowers Iwahori to spherical if the residual representation
is unramified with nonscalar Frobenius.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity

open Nat (Primes)

/-- Level lowering theorem. -/
class Mazur : Prop where
  lower {p q : Primes} {ρ : Res p} {P : Panel} :
    ρ.Good → P.Good p → P.Basic → q ≠ p → P q = .iw →
    (ρ.loc q).Unram →
    (¬ ∃ c : ZMod p, (ρ (FrobQ q)).val = c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) →
    P.Occurs ρ → (P.set q .sph).Occurs ρ


end OAI.NumberTheory.Transcendence.Modularity
