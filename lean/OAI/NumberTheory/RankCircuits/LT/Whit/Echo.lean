module
public import OAI.NumberTheory.RankCircuits.LT.Whit.Signal
public import OAI.NumberTheory.RankCircuits.LT.Finite.Action
public import OAI.NumberTheory.RankCircuits.LT.Theta.Flute.Conductor

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K]

variable {S : Set Primes} {ω : (Ade K)ˣ →* ℂ} {t : Tones K}
variable {f g : GL2 (Ade K) → ℂ}

variable {p : Primes}

lemma upper_echo {v : Place K} {g} {u} (e : v.readG g = diagA u) (x) :
    g * v.postG (upper x) = upper (v.send (u.val*x)) * g := by
  rw [← v.postG_upper]
  refine Ade.ext_readG ?_
  intro w
  rw [map_mul, map_mul]
  obtain rfl|ne := eq_or_ne w v
  · rw [Place.readG_postG, Place.readG_postG, e]
    apply GL2.ext <;> simp
  · rw [Place.readG_postG_of_ne ne, Place.readG_postG_of_ne ne, mul_one, one_mul]

namespace Singer
variable (hf : Singer S ω t f) (hp : p ∈ S) (good : Good K p) (v : Spot K (some p))
include hf hp good

lemma vv_integral {x u} (e : v.place.readG x = diagA u)
    (ne : voice f x ≠ 0) : ‖u.val‖ ≤ 1 := by
  refine (good.conductor v _).mp ?_
  intro y hy
  have h := hf.vv_ball hp v x (upper y) (Spot.upper_mem_ballG.mpr hy)
  rw [upper_echo e, hf.vv_upper, Place.ψ_send] at h
  exact mul_left_eq_self₀.mp h |>.resolve_right ne

lemma vv_recur {x u} (e : v.place.readG x = diagA u)
    (hu : ‖u.val‖ ≤ 1) :
    v.rootQ * (t p v * voice f x) =
      v.size * voice f (x * diagA v.P) + ω v.P * voice f (x * (diagA v.P)⁻¹) := by
  have h := v.T_act good (continuous_voice hf.continuous)
    (hf.vv_fixed (hf.sph p hp v)) x
  have sum (y) (hy : y ∈ v.reps) :
      voice f (x * v.place.postG (upper y) * diagA v.P) = voice f (x * diagA v.P) := by
    rw [upper_echo e, mul_assoc, hf.vv_upper, Place.ψ_send]
    have : v.place.ψ (u.val*y) = 1 := (good.conductor v _).mpr hu _ (v.reps_norm hy)
    rw [this, one_mul]
  rw [Finset.sum_congr rfl sum, Finset.sum_const, nsmul_eq_mul, v.card_reps good, hf.vv_tone p hp,
    Pi.smul_apply, smul_eq_mul] at h
  rw [h, mul_inv_cancel_left₀ v.rootQ_ne_zero,
    ← hf.vv_center, mul_assoc, ← diagA_mul_diagD, inv_mul_cancel_left]

lemma vv_good {x} (hx : v.place.readG x = 1) (hz : voice f x = 0) (z : v.Fˣ) :
    voice f (x * v.place.postG (diagA z)) = 0 := by
  let y (a : v.Fˣ) := x * v.place.postG (diagA a)
  have e (a) : v.place.readG (y a) = diagA a := by
    unfold y; rw [map_mul, hx, one_mul, Place.readG_postG]
  have small (a) (ha : 1 ≤ ‖a.val‖) : voice f (y a) = 0 := by
    by_contra ne
    exact ne ((hf.vv_ball hp v x (diagA a) (Spot.diagA_mem_ballG.mpr
      ((hf.vv_integral hp good v (e a) ne).antisymm ha))).trans hz)
  have pos : 0 < ‖v.pi.val‖ := norm_pos_iff.mpr v.pi.ne_zero
  have lt : ‖v.pi.val‖ < 1 := by simpa using v.norm_p_lt_one
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr z.ne_zero) lt
  suffices ∀ a : v.Fˣ, ‖v.pi.val‖ ^ n ≤ ‖a.val‖ → voice f (y a) = 0 from this z hn.le
  clear hn
  induction n with
  | zero => simpa using small
  | succ n ih =>
    intro a ha
    obtain high|lo := le_or_gt 1 ‖a.val‖
    · exact small _ high
    let b := a / v.pi
    have hb : ‖v.pi.val‖ ^ n ≤ ‖b.val‖ := by
      rw [Units.val_div_eq_div_val, norm_div, le_div_iff₀ pos]
      exact ha
    have shift (c) : y c * diagA v.P = y (c * v.pi) := by
      unfold y; rw [Spot.P, ← Place.postG_diagA, mul_assoc, ← map_mul, ← map_mul]
    have down : y b * (diagA v.P)⁻¹ = y (b/v.pi) := by
      rw [mul_inv_eq_iff_eq_mul, shift, div_mul_cancel]
    have up : y b * diagA v.P = y a := by rw [shift, show b*v.pi = a from div_mul_cancel ..]
    have hb' : ‖b.val‖ ≤ 1 := by
      rw [Units.val_div_eq_div_val, norm_div, div_le_one pos, Spot.coe_pi]
      exact (good.bound v).mp lo
    have high : ‖v.pi.val‖ ^ n ≤ ‖(b / v.pi).val‖ := by
      rw [Units.val_div_eq_div_val, norm_div]
      exact hb.trans (le_div_self (norm_nonneg _) pos lt.le)
    have r := hf.vv_recur hp good v (e b) hb'
    rw [up, down, ih _ hb, ih _ high, mul_zero, mul_zero, mul_zero, add_zero] at r
    have : (v.size : ℂ) ≠ 0 := by rw [← v.rootQ_sq]; exact pow_ne_zero _ v.rootQ_ne_zero
    exact (mul_eq_zero.mp r.symm).resolve_left this
