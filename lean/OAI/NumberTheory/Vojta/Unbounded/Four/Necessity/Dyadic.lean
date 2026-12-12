module

public import OAI.NumberTheory.Transcendence.Arith.Adelic.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic

/-!
# Sequences approaching infinity at dyadic places

* In genus one we'll start sufficiently close to the point at infinity
  of a cubic, and repeatedly apply the duplication formula. We only
  need the explicit formulas, not the group law.
  (See also Mathlib's EllipticCurve.Affine.Formula for general
  Weierstrass curves.)
* The corresponding genus zero construction uses squaring, as in the
  paper (there cubing and the prime 3).
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four.Necessity
open OAI.NumberTheory.Transcendence.Arith

public abbrev p2 : Nat.Primes := ⟨2, Nat.prime_two⟩

variable {k : Type} [Field k]

@[expose]
public def Fast (x : ℕ → k) : Prop :=
  ∀ v : Emb k, v.base = some p2 →
    1 < v.abv (x 0) ∧ ∀ n, 2 * v.abv (x n) ≤ v.abv (x (n + 1))

section
variable {x : ℕ → k} (h : Fast x) {v : Emb k} (hv : v.base = some p2)
include h hv

lemma lower (n : ℕ) : 2 ^ n < v.abv (x n) := by
  induction n with
  | zero => simpa using (h v hv).1
  | succ n ih =>
    rw [pow_succ']
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left ih (by norm_num)) ((h v hv).2 n)

lemma mono : StrictMono (fun n => v.abv (x n)) := by
  refine strictMono_nat_of_lt_succ ?_
  intro n
  have h₀ : 0 < v.abv (x n) := lt_trans (by positivity) (lower h hv n)
  linarith [(h v hv).2 n]

public lemma Fast.proximity (n : ℕ) :
    n * Real.log 2 ≤ Real.log (v.abv (x n)) := by
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (lower h hv n).le

end

private lemma v2 {v : Emb k} (hv : v.base = some p2) : v.abv 2 = 2⁻¹ := by
  rcases v with ⟨p, f⟩
  change p = _ at hv
  subst p
  rw [← Emb.norm_hom, map_ofNat]
  simpa only [map_ofNat] using (PadicAlgCl.norm_extends 2 (2 : ℚ_[2])).trans
    (show ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ by simpa using (Padic.norm_p (p := 2)))

section
variable [CharZero k] [Algebra.IsAlgebraic ℚ k]

private lemma exists_v : ∃ v : Emb k, v.base = some p2 :=
  ⟨⟨_, (IsAlgClosed.lift (R := ℚ)).toRingHom⟩, rfl⟩

public lemma Fast.injective {x : ℕ → k} (h : Fast x) : Function.Injective x := by
  obtain ⟨_, hv⟩ := exists_v (k := k)
  exact fun _ _ hij => (mono h hv).injective (congrArg _ hij)

end

public lemma rational : Fast (fun n => ((9 : k) ^ (2 ^ n) - 1)⁻¹) := by
  intro v hv
  have h := v.isNonarchimedean (by simp [hv])
  have value (n : ℕ) :
      v.abv ((9 : k) ^ (2 ^ n) - 1) = (2⁻¹ : ℝ) ^ (n + 3) := by
    induction n with
    | zero =>
      rw [show (9 : k) ^ (2 ^ 0) - 1 = 2 ^ 3 by ring, map_pow, v2 hv]
    | succ n ih =>
      rw [pow_succ, pow_mul,
        show ∀ z : k, z ^ 2 - 1 = (2 + (z - 1)) * (z - 1) from fun _ => by ring,
        map_mul, h.add_eq_left_of_lt (AbsoluteValue.map_neg v.abv), v2 hv, ih]
      · exact (pow_succ' _ _).symm
      · rw [ih, v2 hv]
        simpa using pow_lt_pow_right_of_lt_one₀ (by norm_num) (show (2⁻¹ : ℝ) < 1 by norm_num)
          (show 1 < n + 3 by omega)
  simp only [map_inv₀, value, inv_pow, inv_inv]
  exact ⟨by norm_num, fun n => (pow_succ' (2 : ℝ) (n + 3)).symm.le⟩

section

private def s (a : k) (P : k × k) := (3 * P.1 ^ 2 + a) / (2 * P.2)
private def t (a : k) (P : k × k) := s a P ^ 2 - 2 * P.1
private def dup (a : k) (P : k × k) : k × k :=
  (t a P, s a P * (P.1 - t a P) - P.2)

private def On (a b : k) (P : k × k) := P.2 ^ 2 = P.1 ^ 3 + a * P.1 + b

variable {a b : k} {P : k × k}

private lemma on_dup (hp : On a b P) (hy : 2 * P.2 ≠ 0) : On a b (dup a P) := by
  have hs : s a P * (2 * P.2) = 3 * P.1 ^ 2 + a := div_mul_cancel₀ _ hy
  unfold On at *
  change (s a P * (P.1 - t a P) - P.2) ^ 2 = t a P ^ 3 + a * t a P + b
  have ht : s a P ^ 2 = t a P + 2 * P.1 := (sub_add_cancel ..).symm
  linear_combination hp + (t a P - P.1) * hs + (P.1 - t a P) ^ 2 * ht

private lemma jump (hp : On a b P) {v : Emb k} (hv : v.base = some p2)
    (hP : max 1 (max (v.abv a) (v.abv b)) < v.abv P.1) :
    On a b (dup a P) ∧ v.abv (dup a P).1 = 4 * v.abv P.1 := by
  simp only [max_lt_iff] at hP
  obtain ⟨hx, ha, hb⟩ := hP
  have hx0 : 0 < v.abv P.1 := by linarith
  have hx2 : v.abv P.1 ≤ v.abv P.1 ^ 2 := by nlinarith
  have hx3 : v.abv P.1 ≤ v.abv P.1 ^ 3 := by nlinarith
  have h := v.isNonarchimedean (by simp [hv])
  have h2 := v2 hv
  have h3 : v.abv 3 = 1 := by
    rw [show (3 : k) = 1 + 2 by ring, h.add_eq_left_of_lt (AbsoluteValue.map_neg v.abv), map_one]
    rw [h2, map_one]
    norm_num
  have hy : v.abv P.2 ^ 2 = v.abv P.1 ^ 3 := by
    rw [← map_pow, hp, add_assoc, h.add_eq_left_of_lt (AbsoluteValue.map_neg v.abv), map_pow]
    apply lt_of_le_of_lt (h _ _)
    rw [map_mul, map_pow]
    refine max_lt ?_ (hb.trans_le hx3)
    rw [pow_succ]
    exact mul_lt_mul_of_pos_right (ha.trans_le hx2) hx0
  have hs : v.abv (s a P) ^ 2 = 4 * v.abv P.1 := by
    rw [s, map_div₀, h.add_eq_left_of_lt (AbsoluteValue.map_neg v.abv), map_mul, h3, map_pow,
      one_mul, map_mul, h2, div_pow, mul_pow, hy]
    · field_simp
      norm_num
    · rw [map_mul, h3, map_pow, one_mul]
      exact ha.trans_le hx2
  constructor
  · apply on_dup hp
    rw [← map_ne_zero v.abv, map_mul, h2]
    intro he
    have hy0 : v.abv P.2 = 0 := by linarith
    rw [hy0] at hy
    linarith
  · change v.abv (s a P ^ 2 - _) = _
    rw [sub_eq_add_neg, h.add_eq_left_of_lt (AbsoluteValue.map_neg v.abv), map_pow, hs]
    rw [AbsoluteValue.map_neg, map_mul, map_pow, h2, hs]
    linarith

private lemma dup_mem [CharZero k] {E : IntermediateField ℚ k}
    (ha : a ∈ E) (hx : P.1 ∈ E) (hy : P.2 ∈ E) :
    (dup a P).1 ∈ E ∧ (dup a P).2 ∈ E :=
  have hs : s a P ∈ E := E.div_mem (E.add_mem (E.mul_mem (ofNat_mem _ 3) (pow_mem hx 2)) ha)
    (E.mul_mem (ofNat_mem _ 2) hy)
  have ht : t a P ∈ E := E.sub_mem (pow_mem hs 2) (E.mul_mem (ofNat_mem _ 2) hx)
  ⟨ht, E.sub_mem (E.mul_mem hs (E.sub_mem hx ht)) hy⟩

end

/-- On a short Weierstrass model one can make `x` arbitrarily large
simultaneously at *all* places above 2, staying in one fixed number field. -/
public theorem elliptic [CharZero k] [Algebra.IsAlgebraic ℚ k] [IsAlgClosed k] (a b : k) :
    ∃ x y : ℕ → k,
      (∀ n, y n ^ 2 = x n ^ 3 + a * x n + b) ∧ Fast x ∧
      ∃ (E : IntermediateField ℚ k), FiniteDimensional ℚ E ∧ ∀ n, x n ∈ E ∧ y n ∈ E := by
  let lim (c : k) := Real.exp ((minpoly ℚ c).natDegree * height c)
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (max 1 (max (lim a) (lim b)))
    (show (1 : ℝ) < 2 by norm_num)
  let x := ((2 : k) ^ m)⁻¹
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 3 + a * x + b) (by decide : 0 < 2)
  let z (n : ℕ) := (dup a)^[n] (x, y)
  have succ (n) : z (n + 1) = dup a (z n) := Function.iterate_succ_apply' ..
  have near (n : ℕ) (v : Emb k) (hv : v.base = some p2) :
      On a b (z n) ∧ max 1 (max (v.abv a) (v.abv b)) < v.abv (z n).1 := by
    induction n with
    | zero =>
      refine ⟨hy, ?_⟩
      change _ < v.abv ((2 ^ m)⁻¹)
      rw [map_inv₀, map_pow, v2 hv, inv_pow, inv_inv]
      exact lt_of_le_of_lt (max_le_max le_rfl (max_le_max (v.abv_le a) (v.abv_le b))) hm
    | succ n ih =>
      rw [succ]
      obtain ⟨on', growth⟩ := jump ih.1 hv ih.2
      rw [growth]
      exact ⟨on', ih.2.trans_le (le_mul_of_one_le_left (v.abv.nonneg _) (by norm_num))⟩
  obtain ⟨v, hv⟩ := exists_v (k := k)
  refine ⟨fun n => (z n).1, fun n => (z n).2, fun n => (near n v hv).1, ?_, ?_⟩
  · intro w hw
    refine ⟨(max_lt_iff.mp (near 0 w hw).2).1, fun n => ?_⟩
    obtain ⟨hn, hn'⟩ := near n w hw
    beta_reduce
    rw [succ, (jump hn hw hn').2]
    exact mul_le_mul_of_nonneg_right (by norm_num) (w.abv.nonneg _)
  · refine ⟨IntermediateField.adjoin ℚ {x, y, a}, ?_, fun n => ?_⟩
    · exact IntermediateField.finiteDimensional_adjoin
        fun c _ => Algebra.IsIntegral.isIntegral c
    · have sub := IntermediateField.subset_adjoin ℚ ({x, y, a} : Set k)
      induction n with
      | zero => exact ⟨sub (show x ∈ _ from by simp), sub (show y ∈ _ from by simp)⟩
      | succ n ih =>
        beta_reduce
        rw [succ]
        exact dup_mem (sub (by simp)) ih.1 ih.2

end OAI.NumberTheory.Vojta.Unbounded.Four.Necessity
