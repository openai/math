module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Dealer

/-!
# Visibility erosion allowance

A convenient fixed multiple of a bid's visibility damage as a function
of mask width.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris.Bid

open Filter Topology

def erosion (b : Bid) (d : ℕ) (δ : ℝ) : ℝ := 2 * 2^d * b.damage δ

variable {b : Bid}

lemma Good.erosion_pos (g : b.Good) (d : ℕ) {δ : ℝ} (h : 0 < δ) :
    0 < b.erosion d δ :=
  mul_pos (by positivity) (mul_pos g.c_pos (Real.rpow_pos_of_pos h _))

lemma Good.erosion_tendsto (g : b.Good) (d : ℕ) :
    Tendsto (b.erosion d) (𝓝 0) (𝓝 0) := by
  have t : Tendsto (fun x : ℝ => x ^ b.γ) (𝓝 0) (𝓝 ((0:ℝ)^b.γ)) :=
    tendsto_id.rpow_const (.inr g.γ_pos.le)
  unfold erosion damage
  simpa only [Real.zero_rpow g.γ_pos.ne', mul_zero] using
    ((t.const_mul b.c).const_mul (2 * 2 ^ d : ℝ))

lemma Good.eventually_erosion_lt (g : b.Good) (d : ℕ) {x : ℝ} (h : 0 < x) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), b.erosion d δ < x :=
  (g.erosion_tendsto d).eventually (gt_mem_nhds h)

end OAI.NumberTheory.Langlands.LatticeModifications.Iris.Bid
