module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.Couplings.SectorCosts
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Entropy
import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.MatrixLaws

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
variable [HasFullValueGroup]

/-!
# Entropy bounds for complementary sectors

Nonarchimedean analogue of
`OAI.NumberTheory.Transcendence.Schanuel.Presentation.Entropy`.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open Matrix hiding vec
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ThermalPrice TensorBound
namespace TensorBound.Cross

lemma Reward.amplitudeₚ {w v p x y d t : ℝ} (h : Reward w v p x y d)
    (hw : 0 < w) (hv : 0 < v) (hp : 0 ≤ p) (ht : 0 < t) (M : ℝ) :
    ∃ c : ℂ, (ν c ^ t * x) ^ w⁻¹ = p ∧
      p * (v + d - M) ≤
        (ν c ^ t * y) ^ v⁻¹ * (v / Real.exp (M/v)) := by
  obtain ⟨c, hc⟩ := h.amplitude hw hv hp ht M
  by_cases hz : c = 0
  · subst c
    exact ⟨0, by simpa using hc⟩
  · exact ⟨HasFullValueGroup.exp (Real.log ‖c‖), by simpa [Real.exp_log (norm_pos_iff.mpr hz)]⟩

variable {X Y : Type} {a : ℝ} {m : PortLayout}
variable [Fintype X] [Fintype Y] [Nonempty (X ⊕ Y)]
variable (x : ValuedDualFrame m (X ⊕ Y) a) (v : m.port) (b : ValuedVolumeData)

local notation "g" => x.gen
local notation "g'" => x.flip.gen

open Tensor.Flat

lemma rewardsₚ (r : Plane) {k p q w : ℝ} (hk : 0 < k)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hone : p+q = 1) {d e : ℝ} :
    let s := b.flip.hub k
    let u := width (hall m r s)
    let pay := b.price.ρ (input g r)
    let get := b.price.ρ (output g r s)
    0 < w → width (lobby m r) ≤ w → 0 < u →
    Reward w u p (pay (vec (raw g))) (get (vec (signal g v))) d →
    Reward w u q (pay (vec (vac g v)))
      (get (vec (@id (ℂ → Dst g) (remoteₚ g') 0))) e →
    p * d + q * e ≤ price g a k * Real.log 2 := by
  intro s u pay get hw hw' hu hx hy
  let M := price g a k * Real.log 2
  obtain ⟨α, hα, oα⟩ := hx.amplitudeₚ hw hu hp b.tpos M
  obtain ⟨β, hβ, oβ⟩ := hy.amplitudeₚ hw hu hq b.tpos M
  have low (z : ℂ) (hz : ν z = ν α) :
      pay (z • vec (raw g) + β • vec (vac g v)) ≤ 1 := by
    apply (Real.rpow_le_rpow_iff (b.price.nonneg ..) zero_le_one (inv_pos.mpr hw)).mp
    refine (b.price.add _ (Finset.insert_nonempty ..) (input_supp g r) hw hw' _ _).trans ?_
    rw [NonarchimedeanPrice.smul, NonarchimedeanPrice.smul, hz, hα, hβ, hone, Real.one_rpow]
  have out := Real.rpow_le_rpow (b.price.nonneg ..)
    (exchangeₚ x v b r hk α β low) (inv_nonneg.mpr hu.le)
  have E : 2 ^ price g a k = Real.exp M := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), mul_comm]
  have split :
      get (α • vec (signal g v) + β • vec (@id (ℂ → Dst g) (remoteₚ g') 0)) ^ u⁻¹ =
      get (α • vec (signal g v)) ^ u⁻¹ + get (β • vec (@id (ℂ → Dst g) (remoteₚ g') 0)) ^ u⁻¹ :=
    split_priceₚ (g').shadow v b _ _ hu α β
  unfold get at split
  rw [split, NonarchimedeanPrice.smul, NonarchimedeanPrice.smul,
    E, ← Real.exp_mul, ← div_eq_mul_inv] at out
  have H := add_le_add oα oβ
  rw [← add_mul] at H
  have J := H.trans (mul_le_mul_of_nonneg_right out (by positivity))
  rw [mul_div_cancel₀ _ (Real.exp_pos _).ne'] at J
  change _ ≤ M
  linarith only [J, show (p+q)*(u-M) = u-M by rw [hone, one_mul]]

end TensorBound.Cross
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
