module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.TransportAvailability
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.FrameCost
import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.PathComparison

/-!
# Existence of transport along coded paths

The exponent admissibility conditions of the program ensure the
existence of all necessary legwise arithmetic transports.
-/

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration
open TorusPaths

section

variable {I : Type} {p n L : ℕ} [Fact p.Prime]
variable {C : GrowthScale I} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet C z t tc L} {B : Base P}

private lemma fueled {r : PolylogEncodingShape P.h P.sel} (g : TwoStageEncoding B r) (i : I)
    (arc) (e) (h : PathStep.Allowed arc e) :
    Fueled r (g.leg i e) e arc (C.k i) C.a := by
  intro m hm
  have hs := (r.shape.mem_active.mp hm).1
  cases e with
  | log => simp [TwoStageEncoding.leg, PathStep.selectExceptional] at hs
  | v =>
    change m ∈ r.shape.support (g.code i false) at hs
    refine ⟨?_, g.pos hs, by simp [PathStep.src], by simp [PathStep.dst]⟩
    cases arc
    · exact g.fits hs
    · exact (g.fits hs).arc (C.one_lt_k i).le (C.a_lt.le.trans (by norm_num))
  | w =>
    obtain rfl := h rfl
    change m ∈ r.shape.support (g.code i true) at hs
    refine ⟨g.fits hs, g.pos hs, by simp [PathStep.src], by simp [PathStep.dst]⟩

end

public theorem HasPathTransport.of_frameCost (cost : FrameCost) : HasPathTransport := by
  intro _ _ p n L _ _ ne D z t tc P B r g d s u l v w y thin matches_geo α
  exact l.outing r cost ne thin g.leg (.of_forall (fueled g)) y matches_geo α

end OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration
