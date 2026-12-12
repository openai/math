module

public import OAI.NumberTheory.Transcendence.MumfordTate.E.EtGeo
public import OAI.NumberTheory.Transcendence.MumfordTate.G.BaseDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.M.Measure

/-!
# Interface: orbit theorem via measurements

This file contains statements to be proved in the orbit argument §E.

* `MeasuredMotion`: the density test implies residual instability of
  an unstable subspace (used in §D).
* `MeasuredOrbit`: orbit theorem on the dual of the measured space,
  the direction where we can directly apply the density test.
* `EtOrbitTheorem`: passage to general spaces by the measurement theorem
  with a twist and subquotient.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.E
open Matrix Groups Filter

class MeasuredMotion : Prop where
  moves {T F : Type} [DecidableEq T] [Fintype T] [DecidableEq F] [Fintype F]
    (C : L.Core T F) (ρ : GQ →* GL T ZHat)
    (hc : Continuous ρ) (hl : L.AllLevels C ρ)
    (H : Subgroup GQ) (hH : IsOpen (H : Set GQ)) (W : Summand T)
    (h : ¬∀ p, ∀ σ ∈ H, MatStable (realize ρ p σ).val (W.over ℂ)) :
    ∀ᶠ q : ℕ in atTop, ∃ σ ∈ H, ∃ x ∈ W.tor, q • x = 0 ∧ mv (ρ σ).val x ∉ W.tor

def MeasuredOrbit : Prop :=
  ∀ {T F : Type} [DecidableEq T] [Fintype T] [DecidableEq F] [Fintype F]
    (C : L.Core T F) (ρ : GQ →* GL T ZHat),
    Continuous ρ → L.AllLevels C ρ →
    ∀ H : Subgroup GQ, IsOpen (H : Set GQ) → OrbitIso (glDual.comp (ρ.comp H.subtype))

def EtOrbitTheorem : Prop :=
  ∀ (geo : GeoPred) (t : Sys ⊥ Unit), GeoClosed geo →
    M.Measures geo t M.trivialAppend → EtOrbit geo

end OAI.NumberTheory.Transcendence.MumfordTate.E
