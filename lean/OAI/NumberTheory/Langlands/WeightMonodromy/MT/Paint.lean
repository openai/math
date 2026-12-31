module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Frames
public import OAI.NumberTheory.Langlands.Bose.Energy

/-!
# Approximation of images by PL fees
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open Analysis.Langlands.Square Filter Topology Set

/-- The image realized by a profile fee `f`. -/
def shadow (f : ℂ → ℝ) : Image := fun x => f (coord x) / radius x

/-- Approximation of an image by PL fees. We ask for a.e. convergence,
a uniform bound relative to `D`, and support compatibility with *all*
closed bands containing the image. -/
structure Paint (g : Image) (f : ℕ → ℂ → ℝ) : Prop where
  tends : ∀ᵐ x ∂rays, Tendsto (fun n => shadow (f n) x) atTop (𝓝 (g x))
  bound : ∃ M : ℝ, ∀ n z, f n z ≤ M * D z
  band {a b : ℝ} : InBand g (Icc a b) → ∀ n, Bose.Band (Real.exp (-b)) (Real.exp (-a)) (f n)
  top {t : ℝ} : TopLE g t → ∀ n z, f n z ≤ t * D z
  energy {m : ℝ} : EnergyLE g m → ∀ n z, f n z ≤ m

def paint (g : Image) : ℕ → ℂ → ℝ :=
  Classical.epsilon (Paint g)

end OAI.NumberTheory.Langlands.WeightMonodromy.MT
