module

public import OAI.Yamabe.RoundSphere.CanonicalBundles
public import OAI.Yamabe.Clutching.ChernWeil
public import OAI.Yamabe.Clutching.ChargeLattice
public import OAI.Yamabe.Manifolds.Solder.InducedOrientation
import OAI.Yamabe.Clutching.SpecialSectors

namespace OAI

set_option autoImplicit false

public section

namespace Yamabe.Clutching

open Manifolds Monopole
open Set

venue X E4
variable [CompactSpace X] [Boundaryless X]

/-- Generalization not assuming X round. -/
theorem classify_chart
    (o : Orientation X) (ho : o.Regular)
    (e : E4 → X) (e' : X → E4)
    (hei : Function.LeftInverse e' e)
    (he : Smooth ⊤ e) (he' : SmoothOn ⊤ e' (range e)) (hopen : IsOpen (range e))
    (hpos : (Orientation.rn 4).PreservesOrientationOn o e univ)
    (y₀ : X) (hy : y₀ ≠ e 0) (h : ℝ × X → X)
    (hs : SmoothOn ⊤ h (Icc 0 1 ×ˢ {e 0}ᶜ))
    (hm : MapsTo h (Icc 0 1 ×ˢ {e 0}ᶜ) {e 0}ᶜ)
    (h01 : ∀ y, y ≠ e 0 → h (0, y) = y₀ ∧ h (1, y) = y)
    (S : Bundle X Spin4) (hS : S.Regular ⊤)
    (B : Bundle X SpinGaugeGroup) (hB : B.Regular ⊤) (hrot : B.rotationBundle = S.spinRot) :
    chargeLattice (charge o B.adjointGaugeBundle) ∧
      ∀ B' : Bundle X SpinGaugeGroup, B'.Regular ⊤ → B'.rotationBundle = S.spinRot →
        charge o B.adjointGaugeBundle = charge o B'.adjointGaugeBundle → ∃ g, B.Gauge B' ⊤ g := by
  let w : Classification.RadialChart X :=
    ⟨e, e', hei, he, he', hopen, y₀, hy, h, hs, hm, h01⟩
  exact Classification.classify (w := w) ⟨ho, hpos⟩ hS hB hrot

end Yamabe.Clutching

namespace Yamabe.RoundSphere

open Manifolds Monopole Clutching
open Set Filter Topology

venue X E4
variable [CompactSpace X] [Boundaryless X]
variable {P : Bundle X SO4}

variable {o : Orientation X} {B B' : Bundle X SpinGaugeGroup}

namespace RoundGeometry

variable (r : RoundGeometry P)

omit [CompactSpace X] [Boundaryless X] [MeasurableSpace X] [BorelSpace X] in
theorem exists_canonical (hB : B.Regular ⊤) (hrot : B.rotationBundle = P) :
    ∃ n g, B.Gauge (r.canonical n) ⊤ g := by
  obtain ⟨n, h⟩ := Classification.tagged (Classification.radialChart r) r.spin_good hB (Classification.rot r hrot)
  exact ⟨n, h.iso (Classification.hasClutchDegrees_canonical r n)⟩

theorem charge_canonical (ho : r.solderForm.orient = o) (n : Fin 3 → ℤ) :
    charge o (r.canonical n).adjointGaugeBundle = ofTriple n := by
  exact (Classification.hasClutchDegrees_canonical r n).charge_eq (Classification.positive r ho) (r.canonical_good n)

theorem gauge_canonical (ho : r.solderForm.orient = o) (hB : B.Regular ⊤)
    (hrot : B.rotationBundle = P)
    {n : Fin 3 → ℤ} (hk : charge o B.adjointGaugeBundle = ofTriple n) :
    ∃ g, B.Gauge (r.canonical n) ⊤ g := by
  exact (Classification.classify (Classification.positive r ho) r.spin_good hB (Classification.rot r hrot)).2 _
    (r.canonical_good n) (Classification.rot r (r.canonical_rot n))
    (hk.trans (r.charge_canonical ho n).symm)

end RoundGeometry

namespace DiffeomorphicSphere

variable {θ : Solder X E4}
variable (hs : DiffeomorphicSphere X) (hP : P.Regular ⊤) (hθ : P.SmoothSolder ⊤ θ) (ho : θ.orient = o)
include hs hP hθ ho

theorem charge_grid (hB : B.Regular ⊤) (hrot : B.rotationBundle = P) :
    chargeLattice (charge o B.adjointGaugeBundle) := by
  obtain ⟨r,hr⟩ := Classification.pack hs hP hθ ho
  exact (Classification.classify (Classification.positive r hr) r.spin_good hB (Classification.rot r hrot)).1

theorem exists_gauge_of_charge (hB : B.Regular ⊤) (hrot : B.rotationBundle = P)
    (hB' : B'.Regular ⊤) (hrot' : B'.rotationBundle = P) (hk : charge o B.adjointGaugeBundle = charge o B'.adjointGaugeBundle) :
    ∃ g, B.Gauge B' ⊤ g := by
  obtain ⟨r,hr⟩ := Classification.pack hs hP hθ ho
  exact (Classification.classify (Classification.positive r hr) r.spin_good hB (Classification.rot r hrot)).2 _
    hB' (Classification.rot r hrot') hk

theorem exists_bundle {k : Node → ℝ} (hk : chargeLattice k) :
    ∃ B : Bundle X SpinGaugeGroup, B.Regular ⊤ ∧ B.rotationBundle = P ∧ charge o B.adjointGaugeBundle = k := by
  obtain ⟨r,hr⟩ := Classification.pack hs hP hθ ho
  obtain ⟨n,rfl⟩ := chargeLattice_iff.mp hk
  exact ⟨_, r.canonical_good n, r.canonical_rot n, r.charge_canonical hr n⟩

end DiffeomorphicSphere

end Yamabe.RoundSphere

end
end OAI
