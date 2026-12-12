module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.MeasuredEff
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ArchReady
public import OAI.NumberTheory.Transcendence.Deep.Lisse.EtTransport

/-!
# Arithmetic transport for premeasurements

The interface combines the étale path theorem and the gauge argument
identifying the resulting integral action.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open Matrix MeasureET Betti

namespace Setup

variable [StiffGeometry]

variable {S : Setup} {τ : ℂ}

/-- Path and level data for a capsule. -/
structure RoutePack (r : S.Capsule τ) (p : Nat.Primes) where
  K : TraceKit S.base.line S.a
  T : BaseTransport S.toStage S.indices K
  arch : ArchComp S T
  D : FlagData S.P K T.rhoC
  layers : Enclosure S T p D r.H
  accompanies : S.Accompanies D.rho

end Setup

/-- Existence for any completion of the archimedean data. -/
def EtReady : Prop :=
  ∀ [StiffGeometry] {S : Setup} {p : Nat.Primes}, S.Weak p →
    ∀ {τ} (r : S.Capsule τ), Nonempty (Setup.RoutePack r p)

theorem MeasuredEff.assemblyStep [ArchReady] (h : EtReady) : MeasuredEff := by
  intro _ S p w
  obtain ⟨τ,hτ⟩ := ArchReady.periodFactor
  obtain ⟨r⟩ := ArchReady.get w hτ
  obtain ⟨g⟩ := h w r
  exact ⟨_, _, _, r.H, _, g.D.continuous_rho, g.layers.levels, g.accompanies⟩

end OAI.NumberTheory.Transcendence.MumfordTate.M
