module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Entropy
import OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.GaussianWidth
import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry

/-!
# Complementary bank inequality
-/

@[expose] public noncomputable section

open Function Filter OAI.NumberTheory.Transcendence.Tensor
open Matrix hiding vec
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ThermalPrice TensorBound
open scoped ComplexConjugate
namespace TensorBound.Cross

variable {X Y : Type}

open Tensor.Flat

lemma dist_opposite (b : VolumeData) {h k : ℝ} (hh : 0 < h) (hk : 0 < k) :
    dist (b.hub h) (b.flip.hub k) = h+k := by
  unfold VolumeData.hub
  rw [VolumeData.flip_side, Side.flip_hub, Side.dist_hub, sub_neg_eq_add, abs_of_pos (by positivity)]

variable [Fintype X] [Fintype Y] (g : Gen (X ⊕ Y)) (b : VolumeData)

section

variable [Nonempty (X ⊕ Y)]

lemma raw_reward (v : g.portLayout.port) {h k L p w u E : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hL : 0 < L) (hp : p ≤ 1) (hx : (Fintype.card X : ℝ) = p * L)
    (hw : w-u+k ≤ E) :
    Reward w u p (b.price.ρ (input g (b.hub h)) (vec (raw g)))
      (b.price.ρ (output g (b.hub h) (b.flip.hub k)) (vec (signal g v)))
      (k * Real.log L - (led g).fee b h + E * Real.log p) := by
  intro pos
  have : Nonempty X := Fintype.card_pos_iff.mp (by
    exact_mod_cast (show (0:ℝ) < Fintype.card X by rw [hx]; positivity))

  rw [raw_price]
  have d := signal_price g v b (b.hub h) (b.flip.hub k)
  refine ⟨Gen.face_pos ..,lt_of_lt_of_le (by positivity) d,?_⟩
  have l := Real.log_le_log (by positivity) d
  rw [dist_opposite _ hh hk,Real.log_rpow (by positivity),
    hx,Real.log_mul pos.ne' hL.ne'] at l
  rw [Gen.fee,hx,Real.log_mul pos.ne' hL.ne']
  linarith only [l, mul_le_mul_of_nonpos_right hw (Real.log_nonpos pos.le hp)]

lemma vac_reward (v : g.portLayout.port) (h : ℝ) {k L p w u E : ℝ}
    (hL : 0 < L) (hd : (Fintype.card (X ⊕ Y) : ℝ) = L)
    (hp : p ≤ 1) (hy : (Fintype.card Y : ℝ) = p * L)
    (hw : w-u+k+b.t/2 ≤ E) :
    Reward w u p (b.price.ρ (input g (b.hub h)) (vec (vac g v)))
      (b.price.ρ (output g (b.hub h) (b.flip.hub k))
        ((atten (X ⊕ Y) : ℂ) • vec (remote g 0)))
      (k * Real.log L + (trail g.shadow).fee b.flip k + E * Real.log p) := by
  intro pos
  have : Nonempty Y := Fintype.card_pos_iff.mp (by
    exact_mod_cast (show (0:ℝ) < Fintype.card Y by rw [hy]; positivity))
  have d := remote_price g b.flip (b.hub h) k
  rw [VolumeData.flip_price] at d
  have l := Real.log_le_log (Gen.face_pos ..) d

  have dpos := lt_of_lt_of_le (Gen.face_pos ..) d
  rw [vac_price,Thermal.smul,Complex.norm_real,Real.norm_of_nonneg (atten_pos _).le,
    atten,hd]
  refine ⟨zero_lt_one, mul_pos (by positivity) dpos, ?_⟩
  rw [Gen.fee,VolumeData.flip_t,Real.log_mul (by positivity) dpos.ne',Real.log_rpow (by positivity),
    Real.log_inv,Real.log_sqrt hL.le,hy,Real.log_mul pos.ne' hL.ne',Real.log_one]
  linarith only [l, mul_le_mul_of_nonpos_right hw (Real.log_nonpos pos.le hp)]

lemma split_le {a h k L p q : ℝ} (tg : g.Thread a) (hh : 0 < h) (hk : 0 < k)
    (hL : 0 < L) (hd : (Fintype.card (X ⊕ Y) : ℝ) = L)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hone : p + q = 1)
    (hx : (Fintype.card X : ℝ) = p * L) (hy : (Fintype.card Y : ℝ) = q * L) :
    let E := 2 * g.portLayout.rad + b.t
    p * (k * Real.log L - (led g).fee b h + E * Real.log p) +
      q * (k * Real.log L + (trail g.shadow).fee b.flip k + E * Real.log q) ≤
      (price g a k + b.t) * Real.log 2 := by
  intro E
  let r := b.hub h
  let s := b.flip.hub k
  have inw : width (lobby g.portLayout r) ≤ h + 2 * g.portLayout.rad := by
    simpa [abs_of_pos hh,lobby,r,VolumeData.hub] using b.side.width_hub_le h g.portLayout.sites_nonempty
      (fun _ => g.portLayout.le_rad)

  have outw : h+k ≤ width (hall g.portLayout r s) := by
    rw [← dist_opposite b hh hk, ← Cap.width_pair]
    apply PeriodRelations.TensorCost.width_mono (Finset.insert_nonempty ..)
    intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx; rcases hx with rfl|rfl <;> simp [hall,lobby,r,s]
  have := b.tpos
  refine rewards g (Classical.arbitrary _) b tg r hk hp hq hone
    (add_pos_of_nonneg_of_pos (PeriodRelations.TensorCost.width_nonneg _) this)
    (add_pos_of_nonneg_of_pos (PeriodRelations.TensorCost.width_nonneg _) (by positivity)) ?_ ?_
  · apply raw_reward g b _ hh hk hL (by linarith) hx
    unfold E
    linarith
  · apply vac_reward g b _ _ hL hd (by linarith) hy
    unfold E
    linarith

end

lemma log_penalty {p : ℝ} (hp : 0 ≤ p) : p - 1 ≤ p * Real.log p := by
  rcases hp.eq_or_lt with e|e
  · subst p; norm_num
  have := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos e) hp
  rwa [mul_sub,mul_inv_cancel₀ e.ne',mul_one] at this

/-- Inequality of complementary sectors. The hubs are opposite, at
independently chosen distances. -/
theorem complementary {a h k : ℝ} (tg : g.Thread a) (hh : 0 < h) (hk : 0 < k) :
    (Fintype.card Y : ℝ) * (trail g.shadow).fee b.flip k ≤
      Fintype.card X * (led g).fee b h +
      Fintype.card (X ⊕ Y) * (4 * (a + g.portLayout.rad + b.t) +
        (far g.portLayout k - k) * Real.log (Fintype.card (X ⊕ Y))) := by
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
    rw [← add_div,div_eq_one_iff_eq hL.ne']
    simp [L]
  have hx : (Fintype.card X : ℝ) = p*L := (div_mul_cancel₀ _ hL.ne').symm

  have hy : (Fintype.card Y : ℝ) = q*L := (div_mul_cancel₀ _ hL.ne').symm
  rw [hx,hy,mul_comm p,mul_comm q,mul_assoc,mul_assoc,← mul_add]
  have t := split_le g b tg hh hk hL rfl hp hq hone hx hy
  let E := 2 * g.portLayout.rad + b.t
  have ep : (price g a k + b.t) * Real.log 2 = far g.portLayout k * Real.log L + a + E * Real.log 2 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [price,bits_eq,Real.logb]
    unfold L E
    field_simp
    ring
  have he : 0 ≤ E := add_nonneg (mul_nonneg (by norm_num) g.portLayout.rad_nonneg) b.tpos.le
  have pen : -E ≤ E * (p * Real.log p + q * Real.log q) := by
    rw [← mul_neg_one]
    apply mul_le_mul_of_nonneg_left _ he
    linarith [log_penalty hp, log_penalty hq]
  rw [ep] at t
  apply mul_le_mul_of_nonneg_left _ hL.le
  linarith only [t,pen, show E * Real.log 2 ≤ E by
      exact mul_le_of_le_one_right he (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]),
    show (p+q)*(k * Real.log L) = k * Real.log L by rw [hone,one_mul],
    tg.nonneg,b.tpos]
