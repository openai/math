module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Market
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.EigerBody
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.TraceBill

/-!
# Binary price sector over a peak

Interface for the coupon footprint calculation. Activate a coupon fee on a
unary Rig, then import it to a peak stage via any Dock.

Under mixed loading by horizontal lines, WP aperture and coupon,
the distribution of row readings of the coupon is supported at 0 and n,
and the total loaded weight at n is the label weight times a calibration
factor (a priori real, possibly signed). We express this via arbitrary test
functions, in a form not requiring the formula for the total weight
already as input.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brocade

variable {R : Roster} {S : Shape R}

def Burst (m : Brocade S) (A : Ordnance S) (c : m.Seal A.D) (n : ℕ+)
    (ν : A.D.Trace) (f : Fan S) (X : A.PeakBody f) (C : X.farm.Crop)
    (G : (S.Panel → ℝ) → ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃Y : A.Rig⦄ ⦃U e⦄, m.Prices c n U Y e →
    ∀ (d : Y.Dock X) (x : S.Panel → ℝ) (z j : ℝ)
      (_ : 0 ≤ j) (test : ℝ → ℝ),
      let a := d.phi.transplant.fee e
      ∑ i, (test ((C.row i).eval a) - test 0) *
        C.load (X.farm.hrz x + j • X.P.xi - z • X.farm.cl a) i =
        (test (n : ℕ) - test 0) * ν.amount U * G x z j

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brocade
