module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop.SceneDefs
public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveHave
public import OAI.NumberTheory.Langlands.Profile.Pull
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleComp
import OAI.NumberTheory.Langlands.Comp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectralEnergy
import OAI.NumberTheory.Langlands.Profile.Translate
import OAI.NumberTheory.Langlands.UDual.Schur

/-! Backdrop energy and change of level / translation. -/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop

open ArithmeticIntersections FundamentalCurve LieQuotient _root_.MeasureTheory
open scoped ENNReal

variable {B : Base} {T : Tower B}

private theorem measure_pull [HaveLevelWave] [B.Valid] [T.Valid]
    {q r : LieQuotient T.K} (h : q ≤ r) (σ : UDual q.G) :
    modeMeasure (T.motion r).retainedᶜ (T.motion r).law
      (σ.comp _ (projOfLE_surjective h)) =
      modeMeasure (T.motion q).retainedᶜ (T.motion q).law σ := by
  have hs := projOfLE_surjective h
  have H := (Tower.push_le h).freq_eq (σ.comp _ hs) σ (σ.char_comp _ hs)
  rw [Tower.freq_lie, Tower.freq_lie, modeZ, modeZ, UDual.dim_comp] at H
  ext s
  have h' := congrArg (fun μ : Measure ℝ ↦ μ s) H
  simp only [Measure.smul_apply, smul_eq_mul] at h'
  have := σ.dim_pos
  exact (ENNReal.mul_right_inj (by positivity) ENNReal.ofReal_ne_top).mp h'


theorem energy_pull [HaveLevelWave] [B.Valid] [T.Valid] (d c : Backdrop T) (h : c.q ≤ d.q)
    (f : Profile c.q.G) :
    d.sky.energy (f.pull (projOfLE h)) = c.sky.energy f := by
  let M (q : LieQuotient T.K) := modeMeasure (T.motion q).retainedᶜ (T.motion q).law
  have hs := projOfLE_surjective h
  change spectralEnergy (M d.q) (fun x ↦ ((f.pull (projOfLE h)).signal x : ℂ)) =
    spectralEnergy (M c.q) (fun x ↦ (f.signal x : ℂ))
  have eq : (fun x ↦ ((f.pull (projOfLE h)).signal x : ℂ)) =
      fun x ↦ (f.signal (TimeGroup.map (projOfLE h) x) : ℂ) :=
    funext fun x ↦ by simp
  rw [eq]
  exact spectralEnergy_comp (f := fun x ↦ (f.signal x : ℂ)) hs (M d.q) (M c.q) (UDual.comp_injective _ hs)
    (fun σ g ↦ UDual.char_comp ..) (measure_pull h) f.signal.integrable.ofReal

theorem energy_left (c : Backdrop T) (f : Profile c.q.G) (z : TimeGroup c.q.G) :
    c.sky.energy (f.left z) =
      ENNReal.ofReal (Real.exp z.1.toAdd) * c.sky.energy f := by
  let a := Real.exp ((1/2) * z.1.toAdd)
  have ha : 0 ≤ a := (Real.exp_pos _).le
  let g := fun x ↦ (f.signal x : ℂ)
  have eq : (fun x ↦ ((f.left z).signal x : ℂ)) = (a : ℂ) • fun x ↦ g (z⁻¹ * x) := by
    rw [Profile.signal, Profile.weight_left]
    funext x
    rw [Profile.smul_apply, Real.coe_toNNReal _ ha, Profile.left_apply, Complex.ofReal_mul]
    rfl
  change spectralEnergy _ (fun x ↦ ((f.left z).signal x : ℂ)) = _ * spectralEnergy _ g
  rw [eq, spectralEnergy_smul, spectralEnergy_mul_left _ (F := g) f.signal.integrable.ofReal]
  congr 1
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ha, ← ENNReal.ofReal_pow ha]
  congr 1
  dsimp [a]; rw [← Real.exp_nat_mul]; congr 1; ring

end OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop
