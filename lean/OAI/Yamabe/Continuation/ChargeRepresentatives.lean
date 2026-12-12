module

public import OAI.Yamabe.RoundSphere.TopologicalSphere
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Manifolds.Solder.InducedOrientation
public import OAI.Yamabe.Monopole.SpinAxes
public import OAI.Yamabe.Manifolds.Bundle.Combined
public import OAI.Yamabe.Clutching.ChernWeil
import OAI.Yamabe.RoundSphere.BundleClassification
import OAI.Yamabe.Manifolds.ChartCalculus
import OAI.Yamabe.Manifolds.Solder.OrientationRegularity
import OAI.Yamabe.Monopole.SpinOriented
import OAI.Yamabe.Index.ClutchingInsertion

/-!
# Bundle representatives for each charge

On a topological four-sphere, choose combined bundles over a fixed rotation bundle for all
integral charges. Every compatible bundle is gauge equivalent to the representative of its charge.
-/

namespace OAI

@[expose] public section

namespace Yamabe.Continuation
open Manifolds Monopole RoundSphere Clutching

open scoped Yamabe.NormedInstances

set_option maxSynthPendingDepth 8

venue X E4
variable {P : Bundle X SO4}

/-- Data for working with a choice of combined bundles on a topological sphere. -/
structure ChargeRepresentatives (P : Bundle X SO4) where
  topologicalSphere : TopologicalSphere X
  regularBundle : P.Regular ⊤
  θ : Solder X E4
  solder : P.SmoothSolder ⊤ θ
  representative : (Fin 3 → ℤ) → Bundle X SpinGaugeGroup
  regular_representative (k) : (representative k).Regular ⊤
  rotationBundle_representative (k) : (representative k).rotationBundle = P
  charge_representative {o : Orientation X} (ho : θ.orient = o) (n : Fin 3 → ℤ) :
    charge o (representative n).adjointGaugeBundle = ofTriple n

instance ChargeRepresentatives.fact_regular_representative (r : ChargeRepresentatives P) (k) :
    Fact ((r.representative k).Regular ⊤) := ⟨r.regular_representative k⟩

variable [CompactSpace X] [Boundaryless X]

namespace ChargeRepresentatives

variable (r : ChargeRepresentatives P) {B : Bundle X SpinGaugeGroup}

theorem charge_mem_lattice (hB : B.Regular ⊤) : chargeLattice
    (charge r.θ.orient B.adjointGaugeBundle) :=
  (r.topologicalSphere.classify _ r.solder.orient _ hB).1

theorem gauge_equiv_representative {o : Orientation X} (ho : r.θ.orient = o)
    (hB : B.Regular ⊤) (hrot : B.rotationBundle = P)
    {n : Fin 3 → ℤ} (hk : charge o B.adjointGaugeBundle = ofTriple n) :
    ∃ g, B.Gauge (r.representative n) ⊤ g := by
  subst o
  exact (r.topologicalSphere.classify _ r.solder.orient _ hB).2 _ (r.regular_representative n)
    ((r.rotationBundle_representative n).trans hrot.symm) ((r.charge_representative rfl n).trans hk.symm)

theorem exists_gauge_equiv_representative (hB : B.Regular ⊤) (hrot : B.rotationBundle = P) :
    ∃ n g, B.Gauge (r.representative n) ⊤ g := by
  obtain ⟨n, hn⟩ := chargeLattice_iff.mp (r.charge_mem_lattice hB)
  exact ⟨n, r.gauge_equiv_representative rfl hB hrot hn⟩

end ChargeRepresentatives

theorem exists_chargeRepresentatives {θ : Solder X E4}
    (ht : TopologicalSphere X) (hP : P.Regular ⊤) (hθ : P.SmoothSolder ⊤ θ) :
    ∃ r : ChargeRepresentatives P, r.θ = θ := by
  obtain ⟨p, hp, ho, -⟩ := Index.exists_clutchingInsertion ht hP hθ
  exact ⟨{
    topologicalSphere := ht
    regularBundle := hP
    θ := θ
    solder := hθ
    representative := p.B
    regular_representative := p.regular
    rotationBundle_representative := fun k => (p.rotationBundle_eq k).trans hp
    charge_representative := by
      intro o e k
      rw [← e, ← ho]
      exact p.charge k
  }, rfl⟩

end Yamabe.Continuation

end

end OAI
