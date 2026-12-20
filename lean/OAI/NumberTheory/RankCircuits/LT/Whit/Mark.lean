module
public import OAI.NumberTheory.RankCircuits.LT.Whit.Crowning
public import OAI.NumberTheory.RankCircuits.LT.Outer.GoodOne

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K]

namespace Verse
open Outer

/-- Required central character data. -/
structure Stamp (S : Set Primes) (ω : (Ade ℚ)ˣ →* ℂ) : Prop where
  principal (z) : ω (Ade.diagU z) = 1
  square : ω ^ 2 = 1
  odd : ω (zen.place.postU (-1)) = -1
  values (p) (hp : p ∈ S) (v : Spot ℚ (some p)) : ω v.P = tri p

namespace Stamp
variable {S : Set Primes} {ω : (Ade ℚ)ˣ →* ℂ}
variable (h : Stamp S ω)
include h

lemma crest_pos (u : ℝˣ) (hu : 0 < u.val) : ω (crest u) = 1 := by
  let v := Units.mk0 _ (Real.sqrt_pos.mpr hu).ne'
  rw [show u = v^2 from Units.ext (Real.sq_sqrt hu.le).symm, map_pow, map_pow,
    ← MonoidHom.pow_apply, h.square, MonoidHom.one_apply]

lemma zen_pos (z : zen.Fˣ) (hz : 0 < zen.real zen.deg_rat z) : ω (zen.place.postU z) = 1 := by
  let x := Units.mk0 _ hz.ne'
  convert h.crest_pos x hz using 2
  rw [crest, MonoidHom.comp_apply]
  exact congrArg _ (Units.ext (alg_real _).symm)

private def Mark (S : Set Primes) (ω : (Ade ℚ)ˣ →* ℂ) (d : ℤ) : Prop :=
  ∃ z, Regal z ∧ ω z * tri d = 1 ∧
    ∀ p ∉ S, ∀ v : Spot ℚ (some p), (v.place.readU z).val = d

omit h in
private lemma Mark.mul {a b} : Mark S ω a → Mark S ω b → Mark S ω (a*b) := by
  rintro ⟨x, r, s, k⟩ ⟨y, r', s', k'⟩
  refine ⟨x*y, regal_std.mpr ?_, ?_, ?_⟩
  · intro v; rw [map_mul]
    exact mul_mem (regal_std.mp r v) (regal_std.mp r' v)
  · rw [map_mul, Int.cast_mul, map_mul, mul_mul_mul_comm, s, s', one_mul]
  · intro p hp v
    rw [map_mul, Units.val_mul, k _ hp, k' _ hp, Int.cast_mul]

private lemma mark_neg : Mark S ω (-1) := by
  refine ⟨staff (-1), ⟨staff_zen _, by intros; rw [staff_fin]; simp⟩, ?_, ?_⟩
  · have := h.principal (-1)
    have e : crest (liftU (-1)) = zen.place.postU (-1) := by
      rw [crest, MonoidHom.comp_apply]; congr 1; ext; simp [liftU]
    rw [Int.cast_neg, Int.cast_one, tri_neg_one]
    rwa [split, map_mul, e, h.odd] at this
  · intro p hp v; rw [staff_fin]; simp

private lemma mark_prime (p : Primes) (hp : p ∈ S) : Mark S ω p := by
  let v : Spot ℚ (some p) := default
  refine ⟨_, (pulse_ratio v).inv, ?_, ?_⟩
  · have := h.principal (pulse p)
    have pos : 0 < (liftU (pulse p)).val := by simpa [liftU] using p.prop.pos
    rw [split, map_mul, h.crest_pos _ pos, mul_one] at this
    rw [Int.cast_natCast, ← h.values p hp v, ← map_mul, inv_div, div_mul_cancel, this]
  · intro q hq w
    have ne : w.place ≠ v.place := fun e => hq
      ((Option.some.inj (congrArg Place.row e)).symm ▸ hp)
    rw [inv_div, map_div, Spot.P, readU_skip ne, div_one, staff_fin, val_pulse,
      Rat.cast_natCast, Int.cast_natCast]

private lemma mark_nat (n : ℕ) (ne : n ≠ 0)
    (good : ∀ p : Primes, p.val ∣ n → p ∈ S) : Mark S ω n := by
  induction n using Nat.recOnMul with
  | zero => contradiction
  | one => simpa using h.mark_neg.mul h.mark_neg
  | prime p hp => exact h.mark_prime ⟨p, hp⟩ (good _ dvd_rfl)
  | mul a b ha hb =>
    obtain ⟨na, nb⟩ := mul_ne_zero_iff.mp ne
    rw [Nat.cast_mul]
    exact (ha na (fun p d => good p (dvd_mul_of_dvd_left d _))).mul
      (hb nb (fun p d => good p (dvd_mul_of_dvd_right d _)))

lemma marker (d : ℤ) (ne : d ≠ 0)
    (good : ∀ p : Primes, (p.val : ℤ) ∣ d → p ∈ S) :
    ∃ z, Regal z ∧ ω z * tri d = 1 ∧
    ∀ p ∉ S, ∀ v : Spot ℚ (some p), (v.place.readU z).val = d := by
  have nat := h.mark_nat d.natAbs (by simpa) (fun p hp => good p (by
    rw [← dvd_abs]
    simpa using (Int.ofNat_dvd.mpr hp)))
  rw [Int.natCast_natAbs] at nat
  change Mark _ _ _
  rcases le_total 0 d with dn|dn
  · rwa [abs_of_nonneg dn] at nat
  · simpa [abs_of_nonpos dn] using h.mark_neg.mul nat
