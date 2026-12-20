module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Notes
public import OAI.NumberTheory.RankCircuits.XL.Classic.Score
public import Mathlib.Analysis.Fourier.ZMod

/-! Weak modularity under quadratic twists. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

open OAI.NumberTheory.Transcendence.MixedTate.Modular Filter
open scoped Real

variable {M : ℕ} [NeZero M] {a : ℕ → ℂ}

theorem ripple (ha : a ∈ repertoire) (j : ZMod M) :
    (fun n : ℕ => a n * ZMod.stdAddChar (j * (n : ZMod M))) ∈ repertoire := by
  obtain ⟨f, hs⟩ := ha
  refine ⟨f.slash (Umat (j.val/M)), ?_⟩
  rw [Tone.val_slash]
  convert hs.shift (j.val/M) using 1
  funext n
  have hj := ZMod.stdAddChar_coe (N := M) ((j.val : ℤ) * n)
  push_cast at hj ⊢
  rw [ZMod.natCast_zmod_val] at hj
  rw [hj, ← Complex.exp_nat_mul]
  ring_nf

theorem filter_notes (ha : a ∈ repertoire) (c : ZMod M → ℂ) :
    (fun n : ℕ => c n * a n) ∈ repertoire := by
  obtain ⟨d,rfl⟩ := ZMod.dft.surjective c
  convert repertoire.sum_mem (t := Finset.univ)
    (fun j _ => repertoire.smul_mem (d j) (ripple ha (-j))) using 1
  funext n
  rw [ZMod.dft_apply, Finset.sum_mul, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [smul_eq_mul, Pi.smul_apply, neg_mul]
  ring

theorem rough_factorial (B n : ℕ) : Rough B n ↔ n.Coprime B.factorial := by
  constructor
  · exact fun h => Nat.coprime_of_dvd' fun q hp hd hd' =>
      (not_le_of_gt (h ⟨q,hp⟩ hd) (hp.dvd_factorial.mp hd')).elim
  · intro h q hd
    by_contra! hle
    exact q.2.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd hd (q.2.dvd_factorial.mpr hle))

namespace Atlas

variable {A D : Atlas} {B : ℕ}

theorem WeakMod.eventually_cut (ha : A.WeakMod) :
    ∀ᶠ B : ℕ in atTop, (fun n => (A.cut B n : ℂ)) ∈ repertoire := by
  obtain ⟨B, hB⟩ := A.weakMod_iff.mp ha
  filter_upwards [eventually_ge_atTop B] with b hb
  classical
  let : NeZero b.factorial := ⟨Nat.factorial_ne_zero b⟩
  convert filter_notes hB (fun j : ZMod b.factorial => if IsUnit j then 1 else 0) using 1
  funext n
  simp only [cut, ZMod.isUnit_iff_coprime, ← rough_factorial]
  by_cases h : Rough b n
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (h.mono hb), one_mul]
  · rw [ite_eq_right h, ite_eq_right h, zero_mul, Int.cast_zero]

theorem WeakMod.twist (ha : A.WeakMod)
    {F : Type*} [FunLike F (ZMod M) ℤ] [MonoidHomClass F (ZMod M) ℤ] (χ : F)
    (h : ∀ᶠ q in cofinite, D.trace q = χ q.val * A.trace q) : D.WeakMod := by
  have hu : ∀ᶠ q : Nat.Primes in cofinite, χ q.val ^ 2 = 1 := by
    filter_upwards [large_val M] with q hq
    have hc : IsUnit (q.val : ZMod M) := (ZMod.isUnit_iff_coprime ..).mpr <|
      q.2.coprime_iff_not_dvd.mpr fun hd => not_le_of_gt hq (Nat.le_of_dvd (NeZero.pos M) hd)
    rcases Int.isUnit_iff.mp (hc.map χ) with hp|hp <;> simp [hp]
  obtain ⟨b,hb⟩ := large_iff.mp <| h.and (hu.and (A.often.and D.often))
  obtain ⟨B,hA,hB⟩ := (ha.eventually_cut.and (eventually_ge_atTop b)).exists
  refine D.weakMod_iff.mpr ⟨B, ?_⟩
  convert filter_notes hA (fun j : ZMod M => (χ j : ℂ)) using 1
  funext n
  suffices D.cut B n = χ n * A.cut B n by rw [this, Int.cast_mul]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  simp only [cut]
  split
  case isFalse => rw [mul_zero]
  next hr =>
    have hh := D.hear (fun n => χ n * A.coeff n) ?_ (Nat.pos_of_ne_zero hn) hr
    · simpa using hh.symm
    intro q hq m _ _
    obtain ⟨ht,hχ,hg,hg'⟩ := hb q (hB.trans_lt hq)
    rw [Nat.cast_mul, map_mul, coeff_rec, mul_sub, ht]
    simp only [smul_eq_mul]
    congr 1
    · ring
    split
    · next hd =>
        have he : χ m = χ q.val * χ ((m/q.val : ℕ) : ZMod M) := by
          rw [← map_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hd]
        rw [det, det, ite_eq_left hg, ite_eq_left hg', he, ← mul_assoc (χ q.val), ← sq, hχ]
        ring
    · rw [mul_zero]

theorem WeakMod.agree (ha : A.WeakMod)
    (h : ∀ᶠ q in cofinite, A.trace q = D.trace q) : D.WeakMod :=
  ha.twist (1 : ZMod 1 →* ℤ) (h.mono fun q hq => by simp [hq])

end Atlas
end OAI.NumberTheory.RankCircuits.XL.Classic
