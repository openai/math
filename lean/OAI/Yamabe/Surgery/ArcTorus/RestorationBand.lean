module

public import OAI.Yamabe.Surgery.ArcTorus.RestorationInterval
public import OAI.Yamabe.Surgery.CoframePair
public import OAI.Yamabe.Surgery.ProductGeometry.SurfacePantsData
public import OAI.Yamabe.Surgery.BlockPoint.BasicInstances

namespace OAI

/-!
# Arc torus band specifications

`PreBand` from M raw geometry: products on X band, including across join cuffs.
`PostBand` for surgery: exact geodesic transverse on plateau.
-/

@[expose] public section
noncomputable section

namespace Yamabe.Surgery.ArcTorus

open Set Filter Topology Manifolds ProductGeometry BlockPoint

/-- X-side face coordinates, X first. -/
def xMap (b : Bool) : CollarProduct → BlockPoint :=
  match b with
  | false => secondMap ⟨false, 0⟩
  | true => firstMap ⟨true, 0⟩

/-- Product formulas on the X band. The join-corner cutoff `δ` is
a convenience: typical formula near `p = 0` comes from T, while
near a fixed positive transverse momentum it comes from M seams.
Pre-restoration formulas are needed as ambient germs at points
in the closed blocks (uniformly in the path parameter). -/
structure BandConditions (S R δ : ℝ)
    (w : ℝ → BlockPoint → SignedCalibration (TangentFiber BlockPoint)) : Prop where
  lower : ToricCorner.thin R 1 < δ
  upper : δ < 1 / 128
  face (b : Bool) (z : CollarProduct) : z.1.1 ∈ activeInterval S R →
    (∀ i, δ ≤ Pants.depth i z.2) →
    ∀ᶠ y in 𝓝 z, ∀ D,
      (w D (xMap b y)).pull (diff (xMap b) y) =
        SurfaceCalibration.prod (cusp y.1.1) (pantsStatic y.2)
  join_first (s : Sector) (z : CornerCoord) :
    s.edge.block = false → s.edge.cuff ≠ 0 → s.cuff = 0 →
    z.1.1 ∈ Icc 0 δ → z.2.1 ∈ activeInterval S R →
    ∀ᶠ y in 𝓝 z, ∀ D,
      (w D (sectorMap s y)).pull (diff (sectorMap s) y) =
        SurfaceCalibration.prod (pinchedCollar (ToricCorner.thin R 1) y.1.1) (cusp y.2.1)
  join_second (s : Sector) (z : CornerCoord) :
    s.edge.block = true → s.edge.cuff = 0 → s.cuff ≠ 0 →
    z.1.1 ∈ activeInterval S R → z.2.1 ∈ Icc 0 δ →
    ∀ᶠ y in 𝓝 z, ∀ D,
      (w D (sectorMap s y)).pull (diff (sectorMap s) y) =
        SurfaceCalibration.prod (cusp y.1.1) (pinchedCollar (ToricCorner.thin R 1) y.2.1)

def PreBand (S R : ℝ) (w : ℝ → BlockPoint → SignedCalibration (TangentFiber BlockPoint)) : Prop :=
  ∃ δ, BandConditions S R δ w

/-- Restored product through both join cuffs. -/
def PostBand (S R : ℝ) (w : ℝ → BlockPoint → SignedCalibration (TangentFiber BlockPoint)) : Prop :=
  ∀ (D : ℝ) (b : Bool) (z : CollarProduct),
    z.1.1 ∈ plateau S R →
    z.2 ∈ Pants.core → z.2 ∉ Pants.band 0 →
    (w D (xMap b z)).pull (diff (xMap b) z) =
      SurfaceCalibration.prod (cusp z.1.1) (pantsHyper z.2)

end Yamabe.Surgery.ArcTorus

end

end

end OAI
