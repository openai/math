module

public import OAI.NumberTheory.RankCircuits.XL.EC.Cardinal
public import OAI.NumberTheory.RankCircuits.XL.Reef.Ledge
public import OAI.NumberTheory.RankCircuits.XL.North.Current
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

open North Gal Reef Filter
open Nat (Primes)

lemma three_mod_four {n : ℕ} (hn : n % 4 = 3) : ∃ p : Primes, p.val ∣ n ∧ p.val % 4 = 3 := by
  induction n using induction_on_primes with
  | zero => omega
  | one => omega
  | prime_mul p a hp h =>
    by_cases e : p % 4 = 3
    · exact ⟨⟨p,hp⟩,dvd_mul_right p _,e⟩
    rw [Nat.mul_mod] at hn
    have ha : a % 4 = 3 := by
      have : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 := by omega
      rcases this with u|u|u <;> rw [u] at hn <;> omega
    obtain ⟨q,hq,g⟩ := h ha
    exact ⟨q,hq.trans (dvd_mul_left _ _),g⟩

lemma dark_prime {D : ℤ} (hD : D < 0) (b : ℕ) :
    ∃ p : Primes, b < p.val ∧ ¬ IsSquare (D : ZMod p) := by
  let k := D.natAbs * b.factorial ^ 2
  have kp : 0 < k := mul_pos (by omega) (pow_pos (Nat.factorial_pos _) _)
  obtain ⟨p,v,hp⟩ := three_mod_four (n := k*4 - 1) (by omega)
  have eq : (D : ZMod p) * (2 * (b.factorial : ZMod p)) ^ 2 = -1 := by
    have h := (ZMod.natCast_eq_zero_iff ..).mpr v
    rw [Nat.cast_sub (by omega)] at h
    dsimp [k] at h
    rw [show D = -(D.natAbs : ℤ) from by omega]
    rw [Int.cast_neg, Int.cast_natCast]
    push_cast at h
    linear_combination -h
  refine ⟨p, ?_, fun s => ?_⟩
  · by_contra! le
    have h := (ZMod.natCast_eq_zero_iff ..).mpr (Nat.dvd_factorial p.2.pos le)
    simp [h] at eq
  · have : IsSquare (-1 : ZMod p) := eq ▸ s.mul ⟨_,sq _⟩
    rw [FiniteField.isSquare_neg_one_iff, ZMod.card] at this
    exact this hp

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {A : Classic.Atlas}

lemma strictHasse (A : Classic.Atlas) (q : Primes) (hq : 4 < q.val) :
    A.trace q ^ 2 < 4 * (q : ℤ) := by
  apply lt_of_le_of_ne (A.hasse q)
  intro h
  let n := (A.trace q).natAbs
  have u : n ^ 2 = 4 * q.val := by
    have : (n : ℤ) ^ 2 = 4 * (q : ℤ) := by simpa [n] using h
    exact_mod_cast this
  have : q.val ∣ n ^ 2 := u.symm ▸ dvd_mul_left _ _
  have := Nat.le_of_dvd (show 0 < n by nlinarith) (q.prop.dvd_of_dvd_pow this)
  nlinarith

theorem dark_tate [Ledge] (m : Matches E A) (b : ℕ) :
    ∃ p : Primes, 2 < p.val ∧ b < p.val ∧
      ∃ V : GRep p, Realizes E V ∧ V.Irred := by
  obtain ⟨q,g,hq⟩ := (A.often.and (large_val 4)).exists
  obtain ⟨p,hp,d⟩ := dark_prime (sub_neg.mpr (strictHasse A q hq)) (b+q.val)
  have neq : p ≠ q := by rintro rfl; omega
  have h : 2 < p.val := by omega
  obtain ⟨V,v⟩ := Ledge.tate E p
  refine ⟨p,h,by omega,V,v,irred_of_dark h (loc q (frob q)) ?_⟩
  rw [cycl₁_frob neq, V.bar_tr]
  have e := (m p h V v q (Ne.symm neq)).good g
  rw [GRep.trFr] at e
  rw [e,map_intCast]
  push_cast at d
  exact d

theorem pervasive [Ledge] (m : Matches E A) : A.Pervasive := by
  intro q
  obtain ⟨p,h,hq,V,v,i⟩ := dark_tate m q.val
  exact ⟨p,by rintro rfl; omega,h,V,i,m p h V v⟩
