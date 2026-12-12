module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.KernelCovers


@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.Archipelago

open Topology Function Set Filter SurfaceMetric

/-- Capped surface. -/
structure CappedSurface where
  S : Type
  [top : TopologicalSpace S]
  [chart : ChartedSpace ℂ S]
  [surface : IsSurface S]
  c : Cap S

attribute [instance] CappedSurface.top CappedSurface.chart CappedSurface.surface

/-- Finite holomorphic map (with prolongation). -/
structure Ferry (A B : CappedSurface) where
  base : A.S → B.S
  up : A.c.X → B.c.X
  fin : FiniteHol base
  bar : Prolong A.c B.c base up

variable {I : Type} {a b : I → CappedSurface} {A B : CappedSurface}

/-- Generic degree (same on all components). -/
def Degree (F : Ferry A B) (d : ℕ) : Prop :=
  ∀ᶠ y in cofinite, (F.up ⁻¹' {y}).ncard = d

/-- Disjoint union. -/
structure Pack (a : I → CappedSurface) (A : CappedSurface) where
  shunt : ∀ i, Ferry (a i) A
  bij : Bijective fun x : (i : I) × (a i).S => (shunt x.1).base x.2
  bijUp : Bijective fun x : (i : I) × (a i).c.X => (shunt x.1).up x.2

/-- Diagram, disjoint union of maps. -/
structure Across (P : Pack a A) (Q : Pack b B) (f : ∀ i, Ferry (a i) (b i))
    (F : Ferry A B) : Prop where
  base (i x) : F.base ((P.shunt i).base x) = (Q.shunt i).base ((f i).base x)
  up (i x) : F.up ((P.shunt i).up x) = (Q.shunt i).up ((f i).up x)

/-- Degree and nonemptiness bookkeeping. -/
structure DegreeLaw (F : Ferry A B) (d : ℕ) : Prop where
  interior : Degree F d ↔ ∀ᶠ y in cofinite, (F.base ⁻¹' {y}).ncard = d
  conn [ConnectedSpace B.S] : Degree F d ↔ fiberDegree F.base = d
  occupied [ConnectedSpace B.S] : Degree F d → (0 < d ↔ Nonempty A.S)

structure ShuntLaw (e : Ferry A B) : Prop where
  emb : IsOpenEmbedding e.base
  embUp : IsOpenEmbedding e.up
  cl : IsClopen (range e.base)
  clUp : IsClopen (range e.up)

structure Reality : Prop where
  degree {A B : CappedSurface} (F : Ferry A B) (d) : DegreeLaw F d
  shunt {I : Type} {a : I → CappedSurface} {A : CappedSurface} (P : Pack a A) (i) : ShuntLaw (P.shunt i)
  pack {I : Type} [Finite I] (a : I → CappedSurface) : ∃ A, Nonempty (Pack a A)
  components (B : CappedSurface) :
    ∃ (I : Type) (_ : Finite I) (b : I → CappedSurface),
      Nonempty (Pack b B) ∧ ∀ i, ConnectedSpace (b i).S
  split {I : Type} [Finite I] {b : I → CappedSurface} {A B : CappedSurface}
    (Q : Pack b B) (F : Ferry A B) :
    ∃ (a : I → CappedSurface) (P : Pack a A) (f : ∀ i, Ferry (a i) (b i)), Across P Q f F
  lump {I : Type} [Finite I] {a b : I → CappedSurface} {A B : CappedSurface}
    (P : Pack a A) (Q : Pack b B) (f : ∀ i, Ferry (a i) (b i)) :
    ∃ F, Across P Q f F
  transport {I : Type} [Finite I] {a b : I → CappedSurface} {A B : CappedSurface}
    {P : Pack a A} {Q : Pack b B} {f : ∀ i, Ferry (a i) (b i)} {F : Ferry A B} :
    Across P Q f F → ∀ d, Degree F d ↔ ∀ i, Degree (f i) d

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.Archipelago
