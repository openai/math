module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgScheme
public import OAI.NumberTheory.Transcendence.MumfordTate.H.IVHSParam

/-!
# Lines in the parameter space
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI.Eqns

variable {P : Format} (f δ : Eqns P ℂ) (A : IVHS.Param)

/-- Restriction of a line to an open neighborhood of zero. -/
@[expose] def line : Eqns P A.R :=
  f.map (algebraMap ℂ A.R) + A.t • δ.map (algebraMap ℂ A.R)

theorem line_eval (z : ℂ) (hz : A.Good z) :
    (f.line δ A).map (A.ev z hz) = f + z • δ := by
  rw [line, map_add', map_smul', ← map_comp, ← map_comp,
    show (A.ev z hz).comp (algebraMap ℂ A.R) = RingHom.id _ from
      RingHom.ext (A.ev_const z hz), map_id, map_id, A.ev_t]

theorem line_zero :
    (f.line δ A).map (A.ev 0 A.good_zero) = f := by
  rw [line_eval, zero_smul, add_zero]

end OAI.NumberTheory.Transcendence.MumfordTate.H.CI.Eqns
