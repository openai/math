module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.Couplings.EntropyBounds
import OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.GaussianWidth
import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.DualBound

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
variable [HasFullValueGroup]

/-!
# Cost bounds for complementary sectors

Nonarchimedean analogue of
`OAI.NumberTheory.Transcendence.Schanuel.Presentation.DualBound`.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open Matrix hiding vec
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ThermalPrice TensorBound
namespace TensorBound.Cross

variable {X Y : Type}

open Tensor.Flat

lemma dist_oppositeₚ (b : ValuedVolumeData) {h k : ℝ} (h_pos : 0 < h) (hk : 0 < k) :
    dist (b.hub h) (b.flip.hub k) = h+k := by
  unfold ValuedVolumeData.hub
  rw [ValuedVolumeData.flip_side, Side.flip_hub, Side.dist_hub, sub_neg_eq_add, abs_of_pos (by positivity)]

variable [Fintype X] [Fintype Y] {m : PortLayout} {a : ℝ}
variable (x : ValuedDualFrame m (X ⊕ Y) a) (b : ValuedVolumeData)

local notation "g" => x.gen
local notation "g'" => x.flip.gen

section

variable [Nonempty (X ⊕ Y)]

lemma raw_rewardₚ (v : m.port) {h k L p w u E : ℝ} (h_pos : 0 < h) (hk : 0 < k)
    (hL : 0 < L) (hp : p ≤ 1) (hx : (Fintype.card X : ℝ) = p * L)
    (hw : w-u+k ≤ E) :
    Reward w u p (b.price.ρ (input g (b.hub h)) (vec (raw g)))
      (b.price.ρ (output g (b.hub h) (b.flip.hub k)) (vec (signal g v)))
      (k * Real.log L - (led g).feeₚ b h + E * Real.log p) := by
  intro pos
  have : Nonempty X := Fintype.card_pos_iff.mp (by
    exact_mod_cast (show (0:ℝ) < Fintype.card X by rw [hx]; positivity))

  rw [raw_priceₚ]
  have d := signal_priceₚ g v b (show 0 < dist (b.hub h) (b.flip.hub k) by
    rw [dist_oppositeₚ _ h_pos hk]; positivity)
  refine ⟨Gen.face_posₚ .., lt_of_lt_of_le (by positivity) d, ?_⟩
  have l := Real.log_le_log (by positivity) d
  rw [dist_oppositeₚ _ h_pos hk, Real.log_rpow (by positivity),
    hx, Real.log_mul pos.ne' hL.ne'] at l
  rw [Gen.feeₚ, hx, Real.log_mul pos.ne' hL.ne']
  linarith only [l, mul_le_mul_of_nonpos_right hw (Real.log_nonpos pos.le hp)]

lemma vac_rewardₚ (v : m.port) (h : ℝ) {k L p w u E : ℝ}
    (hL : 0 < L)
    (hp : p ≤ 1) (hy : (Fintype.card Y : ℝ) = p * L)
    (hw : w-u+k ≤ E) :
    Reward w u p (b.price.ρ (input g (b.hub h)) (vec (vac g v)))
      (b.price.ρ (output g (b.hub h) (b.flip.hub k))
        (vec (remoteₚ g' 0)))
      (k * Real.log L + (trail g').feeₚ b.flip k + E * Real.log p) := by
  intro pos
  have : Nonempty Y := Fintype.card_pos_iff.mp (by
    exact_mod_cast (show (0:ℝ) < Fintype.card Y by rw [hy]; positivity))
  have d : (trail g').faceₚ b.flip k ≤
      b.price.ρ (output g (b.hub h) (b.flip.hub k)) (vec (remoteₚ g' 0)) := by
    have he := remote_priceₚ (g').shadow b.flip (b.hub h) k
    rw [Gen.shadow_shadow] at he
    exact he
  have l := Real.log_le_log (Gen.face_posₚ ..) d

  have dpos := lt_of_lt_of_le (Gen.face_posₚ ..) d
  rw [vac_priceₚ]
  refine ⟨zero_lt_one, dpos, ?_⟩
  rw [Gen.feeₚ, hy, Real.log_mul pos.ne' hL.ne', Real.log_one]
  linarith only [l, mul_le_mul_of_nonpos_right hw (Real.log_nonpos pos.le hp)]

lemma split_leₚ {h k L p q : ℝ} (h_pos : 0 < h) (hk : 0 < k)
    (hL : 0 < L)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hone : p + q = 1)
    (hx : (Fintype.card X : ℝ) = p * L) (hy : (Fintype.card Y : ℝ) = q * L) :
    let E := 2 * m.rad
    p * (k * Real.log L - (led g).feeₚ b h + E * Real.log p) +
      q * (k * Real.log L + (trail g').feeₚ b.flip k + E * Real.log q) ≤
      price g a k * Real.log 2 := by
  intro E
  let r := b.hub h
  let s := b.flip.hub k
  have inw : width (lobby m r) ≤ h + 2 * m.rad := by
    simpa [abs_of_pos h_pos, lobby, r, ValuedVolumeData.hub] using b.side.width_hub_le h m.sites_nonempty
      (fun _ => m.le_rad)

  have outw : h+k ≤ width (hall m r s) := by
    rw [← dist_oppositeₚ b h_pos hk, ← Cap.width_pair]
    apply OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.width_mono (Finset.insert_nonempty ..)
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl|rfl <;> simp [hall, lobby, r, s]
  have := m.rad_nonneg
  refine rewardsₚ x (Classical.arbitrary _) b r hk hp hq hone
    (by positivity) inw (lt_of_lt_of_le (by positivity) outw) ?_ ?_
  · apply raw_rewardₚ x b _ h_pos hk hL (by linarith) hx
    unfold E
    linarith
  · apply vac_rewardₚ x b _ _ hL (by linarith) hy
    unfold E
    linarith

end

/-- Inequality of complementary sectors. The hubs are opposite, at
independently chosen distances. -/
theorem complementaryₚ {h k : ℝ} (h_pos : 0 < h) (hk : 0 < k) :
    (Fintype.card Y : ℝ) * (trail g').feeₚ b.flip k ≤
      Fintype.card X * (led g).feeₚ b h +
      Fintype.card (X ⊕ Y) * (4 * (a + m.rad) +
        (far m k - k) * Real.log (Fintype.card (X ⊕ Y))) := by
  rcases isEmpty_or_nonempty (X ⊕ Y) with e|_
  · have : IsEmpty X := ⟨fun x => e.false (.inl x)⟩
    have : IsEmpty Y := ⟨fun y => e.false (.inr y)⟩
    simp
  let L : ℝ := Fintype.card (X ⊕ Y)
  have hL : 0 < L := by unfold L; positivity
  let p := Fintype.card X / L
  let q := Fintype.card Y / L
  have hp : 0 ≤ p := by unfold p; positivity
  have hq : 0 ≤ q := by unfold q; positivity
  have hone : p + q = 1 := by
    rw [← add_div, div_eq_one_iff_eq hL.ne']
    simp [L]
  have hx : (Fintype.card X : ℝ) = p*L := (div_mul_cancel₀ _ hL.ne').symm

  have hy : (Fintype.card Y : ℝ) = q*L := (div_mul_cancel₀ _ hL.ne').symm
  rw [hx, hy, mul_comm p, mul_comm q, mul_assoc, mul_assoc, ← mul_add]
  have t := split_leₚ x b h_pos hk hL hp hq hone hx hy
  let E := 2 * m.rad
  have ep : price g a k * Real.log 2 = far m k * Real.log L + a + E * Real.log 2 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [price, bits_eq, Real.logb, show x.gen.portLayout = m from rfl]
    unfold L E
    field_simp
  have he : 0 ≤ E := mul_nonneg (by norm_num) m.rad_nonneg
  have pen : -E ≤ E * (p * Real.log p + q * Real.log q) := by
    rw [← mul_neg_one]
    apply mul_le_mul_of_nonneg_left _ he
    linarith [log_penalty hp, log_penalty hq]
  rw [ep] at t
  apply mul_le_mul_of_nonneg_left _ hL.le
  linarith only [t, pen, show E * Real.log 2 ≤ E by
      exact mul_le_of_le_one_right he (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]),
    show (p+q)*(k * Real.log L) = k * Real.log L by rw [hone, one_mul],
    x.nonneg]

end TensorBound.Cross
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
