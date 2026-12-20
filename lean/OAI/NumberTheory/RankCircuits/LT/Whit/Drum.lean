module
public import OAI.NumberTheory.RankCircuits.LT.Whit.Royal
public import OAI.NumberTheory.RankCircuits.LT.Outer.Band

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K]

namespace Verse.Royal
open Finset

variable {S : Set Primes} {ω : (Ade ℚ)ˣ →* ℂ}
variable {t : Primes → ℂ} {f : GL2 (Ade ℚ) → ℂ}

private def drum (s : Finset Primes) : ℚˣ := ∏ p ∈ s, pulse p

private lemma drum_cast {R : Type} [DivisionRing R] [CharZero R] (s) :
    ((drum s).val : R) = ((∏ p ∈ s, p.val : ℕ) : R) := by
  have : (drum s).val = (∏ p ∈ s, p.val : ℕ) := by simp [drum]
  rw [this, Rat.cast_natCast]

private lemma drum_inj : Function.Injective (fun s => (drum s).val) := by
  intro s t e; dsimp only at e
  apply Outer.prod_injective
  apply Nat.cast_injective (R := ℝ)
  rw [← drum_cast, ← drum_cast, e]

private lemma drum_other {p} {s} (h : p ∉ s) (v : Spot ℚ (some p)) :
    ‖((drum s).val : v.F)‖ = 1 := by
  rw [drum_cast, norm_nat_one, p.prop.prime.dvd_finsetProd_iff]
  rintro ⟨q, hq, d⟩
  have : p = q := Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop q.prop).mp d)
  exact h (this.symm ▸ hq)

variable (h : Royal S ω t f)
include h

lemma note_div_quiet {p} (hp : p ∈ S) (v : Spot ℚ (some p)) (a : ℚˣ)
    (ha : ‖(a.val : v.F)‖ = 1) (g) :
    note f (a / pulse p) g = 0 := by
  by_contra ne
  have := h.note_integral hp v _ _ ne
  rw [Units.val_div_eq_div_val, Rat.cast_div, val_pulse, Rat.cast_natCast,
    norm_div, div_le_one v.norm_p_pos, ha] at this
  exact v.norm_p_lt_one.not_ge this

private lemma volume (s) (hs : ∀ p ∈ s, p ∈ S) (g) :
    ‖note f (drum s) g‖^2 = (∏ p ∈ s, ‖t p‖^2/(p:ℝ)) * ‖voice f (crown g)‖^2 := by
  induction s using Finset.induction_on with
  | empty => simp [drum, note_one]
  | @insert p s fresh ih =>
    let v : Spot ℚ (some p) := default
    simp only [forall_mem_insert] at hs
    obtain ⟨hp, hs⟩ := hs
    have e := drum_other fresh v
    have recu := h.recur hp v (drum s) e.le g
    rw [h.note_div_quiet hp v _ e, mul_zero, add_zero] at recu
    have pos : 0 < (p:ℝ) := Nat.cast_pos.mpr p.prop.pos
    have vol := congrArg (fun z => ‖z‖^2) recu
    simp only [norm_mul, Complex.norm_natCast, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt pos.le] at vol
    rw [sq (p : ℝ), mul_assoc] at vol
    have d : drum (insert p s) = drum s * pulse p := by rw [drum, prod_insert fresh, mul_comm]; rfl
    rw [d, prod_insert fresh, mul_assoc, ← ih hs, div_mul_eq_mul_div, eq_div_iff pos.ne', mul_comm]
    exact (mul_left_cancel₀ pos.ne' vol).symm

lemma band : Outer.Band t S := by
  obtain ⟨g, hg⟩ := h.audible
  obtain ⟨b, b0, hb⟩ := exists_between (pow_pos (norm_pos_iff.mpr hg) 2)
  have ct : Continuous (fun u => ‖voice f (crown (diagA u * g))‖^2) :=
    ((continuous_voice h.continuous).comp (continuous_crown.comp (by fun_prop))).norm.pow 2
  have loud : ∀ᶠ u in 𝓝 1, b < ‖voice f (crown (diagA u * g))‖^2 :=
    (ct.tendsto _).eventually (eventually_gt_nhds (by simpa))
  rw [Units.isOpenEmbedding_val.isInducing.nhds_eq_comap] at loud
  obtain ⟨U, hU, hV⟩ := loud
  obtain ⟨⟨a, c⟩, ⟨ha, hc⟩, sub⟩ := nhds_basis_Ioo .. |>.mem_iff.mp hU
  obtain ⟨C, B⟩ := h.bounded
  refine ⟨c, hc, C^2/b, ?_⟩
  intro x hx V hV'
  let u := Units.mk0 x hx.ne'
  let y := diagA u⁻¹ * g
  rw [le_div_iff₀ b0, sum_mul]
  refine le_trans ?_ (VoiceScale.bessel (f := fun z => f (upper z * crown y))
    (h.continuous.comp (by fun_prop)) C (fun _ => B _) drum_inj V)
  refine sum_le_sum (fun s hs => ?_)
  obtain ⟨ss, lo, hi⟩ := hV' s hs
  rw [← note_coeff h.continuous h.toSinger.root, h.volume _ ss]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun _ _ => by positivity))
  dsimp only [y]
  rw [← mul_assoc, ← map_mul, ← div_eq_mul_inv]
  apply le_of_lt
  apply hV
  apply sub
  rw [Units.val_div_eq_div_val]
  change ((drum s).val : ℝ)/x ∈ Set.Ioo a c
  rw [drum_cast, Nat.cast_prod]
  exact ⟨ha.trans_le ((one_le_div hx).mpr lo), (div_lt_iff₀ hx).mpr hi⟩
