module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

/-! # A block-divisibility phenomenon in the frame recurrence

Let `M_i` be the 2-by-2 matrix in that recurrence, before
dividing by `6*(i+1)`. The product of p consecutive `M_i`'s
centered at a multiple of p vanishes modulo p (prime p ≥ 5).
This is because of the reflection identity

  M(j) M(0) M(−j) = det * (1 − 36j²) * M(0),

where det = b² − a³ is a scalar.

We work in an arbitrary commutative ring.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular.Den

variable {R : Type*} [CommRing R] (a b : R)

def mat (i : R) (w : R × R) : R × R :=
  let x := (6*i+1) * w.1
  let y := (6*i-1) * w.2
  (-b * x - a * y, -(a^2) * x - b * y)

lemma mat_smul (i c : R) (w : R × R) :
    mat a b i (c • w) = c • mat a b i w := by
  ext <;> simp [mat] <;> ring

lemma reflection (i : R) (w : R × R) :
    mat a b i (mat a b 0 (mat a b (-i) w)) =
      ((b^2 - a^3) * (1-36*i^2)) • mat a b 0 w := by
  ext <;> simp [mat] <;> ring

/-- Iterate for the stated number of steps starting at index i. -/
def evolve (i : R) (w : R × R) : ℕ → R × R
  | 0 => w
  | n+1 => mat a b (i+n) (evolve i w n)

lemma evolve_add (i : R) (w : R × R) (k n : ℕ) :
    evolve a b i w (k+n) = evolve a b (i+k) (evolve a b i w k) n := by
  induction n with
  | zero => simp [evolve]
  | succ n ih => rw [← Nat.add_assoc, evolve, ih, evolve,
      Nat.cast_add, add_assoc]

lemma evolve_smul (i c : R) (w : R × R) (n : ℕ) :
    evolve a b i (c • w) n = c • evolve a b i w n := by
  induction n with
  | zero => simp [evolve]
  | succ n ih => rw [evolve, ih, mat_smul, evolve]

lemma evolve_map {S : Type*} [CommRing S] (f : R →+* S)
    (i : R) (w : R × R) (n : ℕ) :
    Prod.map f f (evolve a b i w n) =
      evolve (f a) (f b) (f i) (Prod.map f f w) n := by
  induction n with
  | zero => simp [evolve]
  | succ n ih =>
    rw [evolve, evolve, ← ih]
    simp [Prod.map, mat, map_ofNat]

private lemma symmetric (h : ℕ) (w : R × R) :
    evolve a b (-h) w (2*h+1) =
      (∏ j ∈ Finset.Icc 1 h, (b^2-a^3) * (1-36*(j:R)^2)) • mat a b 0 w := by
  induction h generalizing w with
  | zero => simp [evolve]
  | succ h ih =>
    rw [show 2*(h+1)+1 = (1+(2*h+1))+1 by omega, evolve, evolve_add,
      show -(↑(h+1):R) + ↑(1+(2*h+1)) = ↑(h+1) by push_cast; ring,
      show -(↑(h+1):R) + ↑(1:ℕ) = -h by push_cast; ring,
      ih, mat_smul]
    rw [evolve, evolve, Nat.cast_zero, add_zero, reflection,
      Finset.prod_Icc_succ_top (by omega), ← mul_smul]

private lemma vanish {p h : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hh : 2*h+1 = p) (hz : (p:R) = 0) (w : R × R) :
    evolve a b (-h) w p = 0 := by
  have h3 : p % 3 ≠ 0 := by
    intro he
    have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero he)
    omega
  let j := (p+1)/6
  have hj : j ∈ Finset.Icc 1 h := Finset.mem_Icc.mpr (by unfold j; omega)
  have hj0 : 1 - 36 * (j:R)^2 = 0 := by
    rw [show (1:R) - 36 * j^2 = -((6*j+1) * (6*j-1)) by ring]
    rcases show 6*j+1 = p ∨ 6*j = p+1 by unfold j; omega with e|e
    · have h := congrArg (Nat.cast : ℕ → R) e
      push_cast at h
      rw [h, hz, zero_mul, neg_zero]
    · have h := congrArg (Nat.cast : ℕ → R) e
      push_cast at h
      rw [h, hz, zero_add, sub_self, mul_zero, neg_zero]
  rw [← hh, symmetric, Finset.prod_eq_zero hj (by rw [hj0, mul_zero]), zero_smul]

private lemma block {p h : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hh : 2*h+1 = p)
    (k : ℕ) (w : R × R) :
    ∃ v, evolve a b (↑(h+1+k*p)) w p = (p:R) • v := by
  let f := Ideal.Quotient.mk (Ideal.span {(p:R)})
  have ker (x) : f x = 0 ↔ (p:R) ∣ x :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have hz := (ker p).mpr dvd_rfl
  rw [map_natCast] at hz
  have hi : f (↑(h+1+k*p)) = -h := by
    rw [map_natCast, eq_neg_iff_add_eq_zero, ← Nat.cast_add,
      show h+1+k*p+h = p+k*p by omega, Nat.cast_add, Nat.cast_mul, hz]
    ring
  have e : Prod.map f f (evolve a b (↑(h+1+k*p)) w p) = 0 := by
    rw [evolve_map, hi]
    exact vanish _ _ hp hp3 hh hz _
  obtain ⟨x,hx⟩ := (ker _).mp (congrArg Prod.fst e)
  obtain ⟨y,hy⟩ := (ker _).mp (congrArg Prod.snd e)
  exact ⟨⟨x,y⟩, Prod.ext hx hy⟩

/-- How many whole blocks fit in n steps (conservative). -/
def gain (p n : ℕ) : ℕ := if 3 < p then n/p - 1 else 0

theorem gain_evolve {p : ℕ} (hp : p.Prime) (w : R × R) (n : ℕ) :
    ∃ v, evolve a b 0 w n = (p:R) ^ gain p n • v := by
  set g := gain p n
  by_cases hg : g = 0
  · simp [hg]
  have hp3 : 3 < p := by unfold g gain at hg; split at hg <;> omega
  obtain ⟨h, hh⟩ := hp.odd_of_ne_two (by omega)
  have iter (k : ℕ) :
      ∃ v, evolve a b 0 w (h+1+k*p) = (p:R)^k • v := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨v,hv⟩ := ih
      obtain ⟨u,hu⟩ := block a b hp hp3 hh.symm k v
      refine ⟨u, ?_⟩
      rw [Nat.succ_mul, ← Nat.add_assoc, evolve_add, hv, zero_add,
        evolve_smul, hu, pow_succ, mul_smul]
  have hn : h+1+g*p ≤ n := by
    have e : g = n/p - 1 := ite_eq_left hp3
    have := Nat.div_mul_le_self n p
    rw [show n/p = g+1 by omega, Nat.succ_mul] at this
    omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨v,hv⟩ := iter g
  rw [hm, evolve_add, hv, evolve_smul]
  exact ⟨_,rfl⟩

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular.Den
