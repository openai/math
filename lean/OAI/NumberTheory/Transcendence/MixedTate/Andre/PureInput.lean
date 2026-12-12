module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.Polar
public import OAI.NumberTheory.Transcendence.Geo.Kahler.HodgePolar
public import OAI.NumberTheory.Transcendence.MixedTate.AV.XMatch
public import OAI.NumberTheory.Transcendence.MixedTate.AV.RAPI

/-! Rotation and polarization inputs via geometric Hodge theory. -/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre

open AGp Groups Matrix MumfordTate

theorem ActionPolar.assemblyStep [ArchTheory] [HodgePolar] (rotates : Rotates) :
    ActionPolar :=
  actionPolar rotates (HodgePolar.polarizes _)

theorem Rotates.assemblyStep [MotiveMatch] [RealizationTheory] : Rotates := by
  intro _ A av n _ _ m r hm
  have := av.connected Theta.qc
  obtain ⟨f, rfl, h⟩ := MotiveMatch.mark av m r hm
  refine ⟨h.realizes.pureWeight, fun θ => ?_⟩
  rw [h.rotation, rot]
  simp only [rotParam, Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv, Complex.ofReal_cos,
    Complex.ofReal_sin]
  rw [← Complex.exp_neg, ← neg_mul, ← Complex.cos_sub_sin_I, ← Complex.cos_add_sin_I]
  congr 2
  · ring
  · field_simp
    ring

end OAI.NumberTheory.Transcendence.MixedTate.Andre
