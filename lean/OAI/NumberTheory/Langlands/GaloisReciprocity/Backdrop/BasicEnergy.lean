module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop.SceneDefs
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Sky.BasicEnergy
import OAI.NumberTheory.Langlands.ArithmeticIntersections.EnergyQuad
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectralEnergy
import OAI.NumberTheory.Langlands.Profile.Weight

/-! Basic energy laws at any backdrop. -/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop

open ArithmeticIntersections Filter

variable {B : Base} {T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B} (c : Backdrop T)

theorem energy_congr {f g : Profile c.sky.G} (h : f =ᵐ[c.sky.κ] (g : c.sky.Z → ℝ)) :
    c.sky.energy f = c.sky.energy g := by
  apply spectralEnergy_congr
  filter_upwards [h] with z hz
  simp
  exact hz

theorem basicEnergy : c.sky.BasicEnergy where
  smul a f := by
    change modeEnergy _ _ (a • f).signal = _ * modeEnergy _ _ f.signal
    have eq : (fun z ↦ ((a • f.signal) z : ℂ)) = (a : ℂ) • fun z ↦ (f.signal z : ℂ) := by
      funext z
      simp
    rw [Profile.signal_smul, modeEnergy, modeEnergy, eq, spectralEnergy_smul]
    congr 2
    simp [← ofReal_norm]
  add f g := by
    change modeEnergy _ _ (f+g).signal ≤ _ * (modeEnergy _ _ f.signal + modeEnergy _ _ g.signal)
    have eq : (fun z ↦ ((f.signal + g.signal) z : ℂ)) =
        (fun z ↦ (f.signal z : ℂ)) + (fun z ↦ (g.signal z : ℂ)) :=
      funext fun _ ↦ Complex.ofReal_add ..
    rw [Profile.signal_add, modeEnergy, eq]
    exact le_self_add.trans_eq
      (spectralEnergy_parallelogram _ f.signal.integrable.ofReal g.signal.integrable.ofReal)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop
