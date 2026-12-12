module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.Geometry.Charts
public import OAI.NumberTheory.Transcendence.Modularity.EC.Iso
import OAI.NumberTheory.Transcendence.IteratedPeriods.LegendreMarkings

/-! # The sheared and literal cubics -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.Geometry

open Modularity

open WeierstrassCurve in
def shear {K : Type} [Field K] [CharZero K]
    (s : R →+* K) {z} (hz : IsSmoothParameter z) (h : s t = z) :
    (short z hz).ellipticCurve.Iso (E.map s) where
  c := ⟨1,(1+z)/3,0,0⟩
  eq := by
    subst z
    apply EC.coe_injective
    rw [EC.change_coe]
    ext
    all_goals
      simp [short, EllipticCohomologyFrame.ShortWeierstrassModel.ellipticCurve, EC.map, E, curve, a, b, variableChange_def]
    all_goals ring

abbrev atZ (z : ℂ) (hz : IsSmoothParameter z) : R →+* ℂ :=
  line.evaluate ⟨_, (good z).mpr hz⟩

abbrev literal (z : ℂ) (hz : IsSmoothParameter z) : EC ℂ :=
  E.map (atZ z hz)

abbrev shearAt (z : ℂ) (hz : IsSmoothParameter z) : (short z hz).ellipticCurve.Iso (literal z hz) :=
  shear (atZ z hz) hz (line.evaluate_coordinate ⟨_, (good z).mpr hz⟩ ())

lemma literal_j (z : ℂ) (hz : IsSmoothParameter z) :
    (literal z hz).j = jInvariant z :=
  (shearAt z hz).j.symm.trans (j_eq hz)

end OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.Geometry
