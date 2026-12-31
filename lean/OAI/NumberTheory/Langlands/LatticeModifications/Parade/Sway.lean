module

public import OAI.NumberTheory.Langlands.LatticeModifications.Film.Box


/-! Price range shift, for bracketed singleton or other earlier rays. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open Lab Film

namespace Parade

variable {ι : Type} {L : Lab ι} {y v : ι → ℝ} {z : ι → ℂ} {a : ℝ}

def sway (y v : ι → ℝ) (z : ι → ℂ) (a : ℝ) : ι → ℂ :=
  z + ic ((a/2) • (v - y))

/-- Imaginary-part bounds. -/
theorem sway_range (hv : L.NN v) (ha : 0 ≤ a) (hz : z ∈ L.ctube)
    (hy : L.Le (a • y) (im z)) :
    L.Le ((a/2) • v) (im (sway y v z a)) ∧
    L.Le (im z) ((2:ℝ) • im (sway y v z a)) := by
  replace hz : L.NN (im z) := hz
  rw [sway, map_add, im_ic]
  constructor
  · rw [le_iff]
    convert (hz.add hy.nn_sub).smul (by norm_num : (0:ℝ) ≤ 2⁻¹) using 1
    module
  · rw [le_iff]
    convert hy.nn_sub.add (hv.smul ha) using 1
    module

theorem sway_box {r x l m} (b : Box L y r z x l m a)
    (hv : L.NN v) {δ : ℝ} (hp : 0 < δ) (hs : δ ≤ 1)
    {u} (hu : L.Le (δ • u) v) :
    Box L u r (sway y v z a) x l (2*m+1) ((δ/2) * a) := by
  have ha := b.unit
  have hm := b.aspect
  have hz : L.NN (im z) := b.ok
  set w := sway y v z a
  have h1 : L.Le ((a/2) • v) (im w) := (sway_range hv ha.le b.ok b.lower).1
  have h2 : L.Le (im z) ((2:ℝ) • im w) := (sway_range hv ha.le b.ok b.lower).2
  have hw : L.NN (im w) := (hv.smul (by positivity)).mono h1
  refine ⟨by positivity, by positivity, hw, ?_, ?_, ?_⟩
  · refine Le.trans ?_ h1
    rw [show δ/2*a = (a/2)*δ by ring, mul_smul]
    exact hu.smul (by positivity)
  · have h : L.Fits (im w - im z) (im w) := by
      constructor
      · rw [le_iff, sub_sub_cancel]; exact hz
      · rw [le_iff, sub_neg_eq_add, ← add_sub_assoc, ← two_smul ℝ]
        exact h2
    have he : x + w = x + z + ic (im w - im z) := by
      dsimp only [w]
      rw [sway, map_add, im_ic, add_sub_cancel_left, ← add_assoc]
    rw [he, add_smul, one_smul, mul_comm 2 m, mul_smul]
    exact (b.point.mono (h2.smul hm)).add h.to_ic
  · intro t ht
    rw [mul_assoc, mul_smul]
    refine ((b.asks t ht).smul (by positivity)).mono ?_
    refine (h2.smul (by positivity)).trans ?_
    rw [smul_smul, div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    simpa using hw.le_smul hs

theorem sway_enters (hv : L.Pos v) (ha : 0 < a) (hz : z ∈ L.ctube)
    (hy : L.Le (a • y) (im z)) :
    sway y v z a ∈ L.tube :=
  (hv.smul (by positivity)).mono (sway_range hv.nn ha.le hz hy).1

end Parade
end OAI.NumberTheory.Langlands.LatticeModifications

