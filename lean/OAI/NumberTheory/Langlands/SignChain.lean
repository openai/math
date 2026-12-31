module

public import OAI.NumberTheory.Langlands.SignExtraction
public import OAI.NumberTheory.Langlands.Law.Blocks
import OAI.NumberTheory.Langlands.NFlag.CrossAction
import OAI.NumberTheory.Langlands.LawShear
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Comparing sign costs

Read k-bit signs in blocks of size s ~ log k.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.NFlag

open InformationTheory.Langlands

open MatIso Real
open scoped BigOperators

variable {I κ : Type*} [Finite I] [Finite κ] [Fintype (κ → Bool)]
  {A : Ac} [Abel A] [Measured A] [QLinear A] {n : ℕ} {P : A}
  (F : NFlag n (Sb (copies I P)))

theorem avgSign_nonneg (addr : I → κ → Bool) : 0 ≤ F.avgSign addr :=
  Finset.expect_nonneg (fun _ _ => d1_nonneg ..)

theorem d1_character_le (addr : I → κ → Bool) (y : κ → Bool) :
    F.d1 (F.along ((character addr y).iso P)) ≤ 2 * F.avgSign addr := by
  let f (z) := F.d1 (F.along ((character addr z).iso P))
  change f y ≤ 2 * 𝔼 z, f z
  rw [two_mul, ← Fintype.expect_const (ι := κ → Bool) (f y)]
  have h : 𝔼 z, f (Walsh.shift y z) = 𝔼 z, f z :=
    Fintype.expect_equiv (Walsh.shift y) _ _ (fun _ => rfl)
  nth_rw 1 [← h]
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro z _
  have he : Walsh.xor (Walsh.shift y z) z = y := by
    funext i
    simp [Walsh.xor]
  unfold f
  have ht := F.d1_along_trans ((character addr (Walsh.shift y z)).iso P)
    ((character addr z).iso P)
  rw [← iso_trans, character_trans, he] at ht
  exact ht

variable (addr : I → κ → Bool)
  {m s : ℕ} (pos : κ ↪ Fin m × Fin s)

private def part (i : Fin m) (z : Fin s → Bool) (b : κ) : Bool :=
  if (pos b).1 = i then z (pos b).2 else false

def chunkBook (hm : m ≤ 2^(s+1)) : KraftBook (Matrix I I ℚ) :=
  .table (s+1) (ι := Fin m) (by simpa using hm)
    (fun i => .table s (ι := Fin s → Bool) (by simp)
      (fun z => .one (character addr (part pos i z)).mat))

omit [Fintype (κ → Bool)] [Finite κ] in
private theorem chunk_path (y : κ → Bool) :
    ∃ w : ℕ → κ → Bool, w 0 = (fun _ => false) ∧ w m = y ∧
      ∀ i : Fin m, ∃ z, w (i.val+1) = Walsh.xor (w i) (part pos i z) := by
  classical
  let w j b := if (pos b).1.val < j then y b else false
  let Y := Function.extend pos y (fun _ => false)
  have hY (b) : Y (pos b) = y b := pos.injective.extend_apply _ _ _
  refine ⟨w, by simp [w], by funext b; simp [w], fun i => ⟨(fun j => Y (i,j)), ?_⟩⟩
  funext b
  by_cases h : (pos b).1 = i
  · subst i
    simp [w, Walsh.xor, part, hY]
  · have : (pos b).1.val < i.val + 1 ↔ (pos b).1.val < i.val := by omega
    simp [w, Walsh.xor, part, this, h]

theorem cost_character_le (hm : m ≤ 2^(s+1)) (hm0 : 0 < m)
    {t : ℕ → ℕ} (ht : 0 < t (s+1+s))
    (h : (chunkBook addr pos hm).All (fun M k => F.MatLoss M (t k)))
    (y : κ → Bool) :
    F.cost (F.along ((character addr y).iso P)) ≤
      36 * (t (s+1+s) * √m) * (2 * F.avgSign addr) := by
  obtain ⟨w, zero, fin, step⟩ := chunk_path pos y
  rw [← fin]
  refine F.cost_le_d1_chain (fun i => (character addr (w i)).iso P)
    (by rw [zero, character_zero, iso_refl]) hm0 ht ?_ (fun _ _ => F.d1_character_le ..)
  intro i hi
  obtain ⟨z,hz⟩ := step ⟨i,hi⟩
  refine ⟨(character addr (part pos ⟨i,hi⟩ z)).iso P, ?_, ?_, ?_, ?_⟩
  · rw [← iso_trans, character_trans]
    exact congrArg (fun x => (character addr x).iso P) hz
  · rw [← iso_symm, symm_character]
  · rw [← iso_trans, ← iso_trans, character_trans, character_trans, Walsh.xor_comm]
  · rw [iso_hom]
    unfold chunkBook at h
    exact ((h.table ⟨i,hi⟩).table z).one

end OAI.NumberTheory.Langlands.NFlag

namespace OAI.NumberTheory.Langlands.Law

open NFlag MatIso Real

theorem Blocks.exists_start {ι : Type*} [Fintype ι] (i : ι) {n : ℕ}
    (h : Fintype.card ι = 2^n) :
    ∃ d : Blocks ι n, d.start = i := by
  classical
  let j : Fin (2^n) := ⟨0, Nat.two_pow_pos n⟩
  let e := (Fintype.equivFinOfCardEq h).setValue i j
  obtain ⟨d,hd⟩ := Blocks.exists_equiv e
  exact ⟨d, hd.trans (e.symm_apply_eq.mpr (Equiv.setValue_eq ..).symm)⟩

private theorem many_bits (D : ℝ) :
    ∃ k₀, ∀ k : ℕ, k₀ ≤ k → 2 ≤ k ∧ D * (Nat.log 2 k : ℝ)^2 ≤ k := by
  have grow (s : ℕ) (hs : 10 ≤ s) : (s:ℝ)^3 ≤ 2^s := by
    induction s, hs using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [pow_succ (2:ℝ) n]
      push_cast
      have hn' : 10 ≤ (n:ℝ) := by exact_mod_cast hn
      have h2 := mul_le_mul_of_nonneg_right hn' (show (0:ℝ) ≤ n by positivity)
      have h3 := mul_le_mul_of_nonneg_right hn' (sq_nonneg (n:ℝ))
      linarith
  obtain ⟨s, hs⟩ := exists_nat_gt D
  refine ⟨max 2 (2^(max 10 s)), fun k hk => ?_⟩
  obtain ⟨hk,h⟩ := max_le_iff.mp hk
  refine ⟨hk, ?_⟩
  obtain ⟨h0,h1⟩ := max_le_iff.mp (Nat.le_log_of_pow_le (by decide) h)
  have hd : D ≤ Nat.log 2 k := hs.le.trans (by exact_mod_cast h1)
  calc
    _ ≤ (Nat.log 2 k : ℝ)^3 := by rw [pow_succ' _ 2]; gcongr
    _ ≤ _ := (grow _ h0).trans (by exact_mod_cast Nat.pow_log_le_self 2 (show k ≠ 0 by omega))

private theorem rate_bound {k : ℕ} (hk : 2 ≤ k) :
    let s := Nat.log 2 k
    (s:ℝ) * √(↑(k/s+1)) ≤ 2 * √((k:ℝ)*log k) := by
  intro s
  have hs : (s:ℝ) ≤ 2 * log k := by
    have h : (2:ℝ)^s ≤ k := by exact_mod_cast Nat.pow_log_le_self 2 (show k ≠ 0 by omega)
    have hh := Real.log_le_log (by positivity) h
    rw [Real.log_pow] at hh
    have h2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    linarith only [hh, mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ s by positivity)]
  have hm : (s:ℝ) * ↑(k/s+1) ≤ 2 * k := by
    have h := Nat.div_mul_le_self k s
    have h2 : s ≤ k := Nat.log_le_self ..
    exact_mod_cast (show s * (k/s+1) ≤ 2 * k by rw [mul_comm]; rw [Nat.succ_mul]; omega)
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  have h := mul_le_mul hm hs (by positivity) (by positivity)
  have lh : (0:ℝ) ≤ (k:ℝ)*log k := mul_nonneg (by positivity) (by linarith [(show (0:ℝ) ≤ s by positivity)])
  rw [Real.sq_sqrt lh]
  linarith only [h]

-- Final numerical step.
private theorem conclude {k : ℕ} (hk : 2 ≤ k) {H R S l a : ℝ}
    (hH : 0 < H) (hs : 0 ≤ S) (hl : 0 ≤ l) (ha : 0 ≤ a)
    (hlg : (4 * H * (134 * (2 * H))^2) * (Nat.log 2 k : ℝ)^2 ≤ k)
    (n : ℕ)
    (sw : S ≤ √(2^n) * (3*R + 134 * (2 * H * (Nat.log 2 k : ℝ))))
    (low : k * (2:ℝ)^n ≤ H * S^2)
    (high : R^2 * l ≤ 36 * (5 * H * (Nat.log 2 k : ℝ) * √(↑(k / (Nat.log 2 k) + 1))) * (2 * a)) :
    √(k / log k) * l ≤ (36 * 36 * 20 * H * H) * a := by
  let D := 134 * (2 * H * (Nat.log 2 k : ℝ))
  have hd : 4 * H * D^2 ≤ k := by
    unfold D
    linarith only [hlg]
  have h1 : (k:ℝ) ≤ H * (3*R + D)^2 := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^n)
    refine (low.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs sw 2) hH.le)).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    unfold D
    ring
  have h2 : (k:ℝ) ≤ 36 * H * R^2 := by
    linarith only [hd,h1,mul_nonneg hH.le (sq_nonneg (3*R-D))]
  have kh : (1:ℝ) < k := by exact_mod_cast hk
  have kp : (0:ℝ) < k := zero_lt_one.trans kh
  have lp := Real.log_pos kh
  apply le_of_mul_le_mul_right _ (show 0 < √((k:ℝ)*log k) by positivity)
  rw [mul_right_comm, ← Real.sqrt_mul (by positivity),
    show (k:ℝ) / log k * (k * log k) = k * (k:ℝ) by rw [mul_comm _ (log k), ← mul_assoc,
      div_mul_cancel₀ _ lp.ne'], Real.sqrt_mul_self kp.le]
  have h3 := mul_le_mul_of_nonneg_left (rate_bound hk)
    (show 0 ≤ 36 * H * (36 * 5 * H * (2 * a)) by positivity)
  linarith only [h3, mul_le_mul_of_nonneg_right h2 hl, mul_le_mul_of_nonneg_left high
    (show 0 ≤ 36 * H by positivity)]

theorem signAPI : SignAPI := by
  constructor
  intro B
  let H := B+1
  have hp : 0 < H := Nat.succ_pos _
  have bh : B ≤ H := Nat.le_succ B
  obtain ⟨k₀, hk₀⟩ := many_bits (4 * (H:ℝ) * (134 * (2 * H))^2)
  refine ⟨36 * 36 * 20 * H * H, by positivity, k₀, ?_⟩
  intro k hk' ι _ n hn i
  obtain ⟨hk,lg⟩ := hk₀ k hk'
  obtain ⟨d,rfl⟩ := Blocks.exists_start i hn
  let e := Equiv.refl (Fin k → Bool)
  let a (x : Slots ι k) := x d.start
  let s := Nat.log 2 k
  have sp : 0 < s := by
    exact Nat.le_log_of_pow_le (by decide) (by simpa using hk : 2^1 ≤ k)
  let m := k/s + 1
  have hm : k ≤ m * s := le_of_lt ((Nat.div_lt_iff_lt_mul sp).mp (Nat.lt_succ_self _))
  have mc : m ≤ 2^(s+1) := (Nat.div_le_self k s).trans_lt (Nat.lt_pow_succ_log_self (by decide) k)
  obtain ⟨pos⟩ : Nonempty (Fin k ↪ Fin m × Fin s) :=
    Function.Embedding.nonempty_of_card_le (by simpa)
  refine ⟨(d.book e).pair (chunkBook a pos mc), ?_⟩
  intro A _ _ _ P j F h low
  let f y := F.motion (character a y)
  obtain ⟨y, -, hy⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine conclude hk (R := f y) (by positivity) F.switchRms_nonneg ((len A).nonneg _)
    (F.avgSign_nonneg a) lg n ?_ (low.trans (by gcongr)) ?_
  · have hcost (t : ℕ) : B * (1+t+s) ≤ (2 * H * s) * (t+1) := by
      calc
        _ ≤ H * (2 * s * (t+1)) := Nat.mul_le_mul bh (by
          have := Nat.mul_le_mul_right t sp
          rw [mul_add, mul_one, mul_assoc]
          omega)
        _ = _ := by ring
    have sw := d.switch_le e F (D := 2 * H * s)
      (fun j => Loss.mono (h.left j) (hcost _)) (fun z => hy z (Finset.mem_univ _))
    push_cast at sw
    exact sw
  · have hm' := F.cost_character_le a pos mc (Nat.succ_pos _)
      (t := fun t => H * (1+t+s)) (by positivity)
      (fun j => Loss.mono (h.right j) (Nat.mul_le_mul_right _ bh)) y
    have c : H * (1 + (s+1+s) + s) ≤ 5 * H * s :=
      (Nat.mul_le_mul_left H (by omega : 1+(s+1+s)+s ≤ 5*s)).trans_eq (by ring)
    refine le_trans ?_ (hm'.trans ?_)
    · unfold f
      rw [motion, disp, rms_sq]
      rcases ((len A).nonneg (copies (Slots ι k) P)).eq_or_lt with h | h
      · rw [← h, mul_zero]; exact cost_nonneg ..
      · rw [div_mul_cancel₀ _ h.ne']
    · have nn := F.avgSign_nonneg a
      gcongr
      exact_mod_cast c

end OAI.NumberTheory.Langlands.Law
