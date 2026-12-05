module

public import OAI.Yamabe.Manifolds.TorusIntegral
public import OAI.Yamabe.Manifolds.ThreeTorus
public import OAI.Yamabe.TorusCap.Hexagonal.Basic
import OAI.Yamabe.Manifolds.Alternating.TopDegree

namespace OAI

/-! Computing oriented form integrals in the unit-determinant hexagonal frame. -/

public section
namespace Yamabe.TorusCap

open Set MeasureTheory Manifolds
open scoped Yamabe.NormedInstances

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem Hexagonal.alt_three (α : Alternating (Fin 3 → ℝ) V 3) :
    α Hexagonal.e = α (fun i => Pi.single i 1) := by
  let A := Hexagonal.hex.toContinuousLinearMap
  have hd : A.det = 1 := Hexagonal.det_hex
  have hv : A ∘ Hexagonal.e = fun i => Pi.single i 1 := funext Hexagonal.hex_e
  rw [← hv, Alternating.apply_end (by simp), hd, one_smul]

theorem orientTor3_intF (ω : Form Tor3 V 3) :
    threeTorusOrientation.integralForm univ ω = ∫ x, ω x Hexagonal.e := by
  simp_rw [Hexagonal.alt_three]
  exact torusOrientation_integralForm 3 ω

end Yamabe.TorusCap

end

end OAI
