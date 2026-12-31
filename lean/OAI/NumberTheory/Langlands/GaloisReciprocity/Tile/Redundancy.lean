module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tile.FrameAPI
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Redundant binary expansions and causal increments

Given n bits of information and n auxiliary b-ary letters, re-encode
in n stages, each carrying a bit and an auxiliary letter. Read as a
dyadic expansion with oversized digits. For a small multiple (≤1/b)
of such an expansion, we can write an equally long dyadic expansion
with bounded digits, to one-cell accuracy. Crucially, we can prepare
each scaled digit knowing just the strictly preceding source digits.
This lets us 'add' the small multiple to another expansion by acting
on its auxiliary letters via controlled translations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tile

variable {n b : ℕ}

open Digit

def readout (d : Fin n → ℝ) : ℝ := ∑ k, d k / N (k.1+1)

lemma readout_add (d d' : Fin n → ℝ) :
    readout (fun k => d k + d' k) = readout d + readout d' := by
  simp [readout,add_div, Finset.sum_add_distrib]

private lemma readout_diff (F : ℕ → ℝ) :
    readout (n := n) (fun k => F (k.1+1) - 2 * F k) = F n / N n - F 0 := by
  simp only [readout]
  have h (k : Fin n) : (F (k.1+1) - 2 * F k) / N (k.1+1) =
      F (k.1+1) / N (k.1+1) - F k / N k := by
    unfold N
    rw [pow_succ]
    field_simp
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => F (i+1) / N (i+1) - F i / N i),
    Finset.sum_range_sub (fun i => F i / N i)]
  simp [N]

lemma readout_le (d : Fin n → ℝ) {B : ℝ} (h : ∀ k, d k ≤ B) (hB : 0 ≤ B) :
    readout d ≤ B := calc
  _ ≤ readout (n := n) (fun _ => -B - 2 * -B) := by
      apply Finset.sum_le_sum
      intro k _
      exact div_le_div_of_nonneg_right (by linarith [h k]) (N_pos _).le
  _ = -B / N n - -B := readout_diff (fun _ => -B)
  _ ≤ B := by
    have hn := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hB) (N_pos n).le
    simpa using sub_le_sub_left hn (-B)

private lemma binary_exists (x : Digit n) :
    ∃ d : Fin n → Digit 1, readout (fun k => (d k).val) = x.toReal := by
  induction n with
  | zero =>
    have hx : x = 0 := @Subsingleton.elim (ZMod 1) _ _ _
    exact ⟨0, by simp [readout,hx]⟩
  | succ n ih =>
    obtain ⟨⟨y,t⟩,rfl⟩ := (merge n 1).surjective x
    obtain ⟨d,hd⟩ := ih y
    refine ⟨Fin.snoc d t, ?_⟩
    rw [toReal_merge]
    unfold readout
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    exact congrArg₂ _ hd (by rw [toReal, N_add]; ring)

abbrev Stripe (n b : ℕ) := Fin n → Digit 1 × ZMod b

namespace Stripe

def digit (x : Stripe n b) (k : Fin n) : ℝ := (x k).2.val + ((x k).1.val : ℝ)

def wide (x : Stripe n b) : ℝ := readout (digit x)

lemma digit_nonneg (x : Stripe n b) (k : Fin n) : 0 ≤ digit x k := by
  unfold digit; positivity

lemma wide_nonneg (x : Stripe n b) : 0 ≤ wide x := by
  unfold wide readout
  exact Finset.sum_nonneg fun k _ => div_nonneg (digit_nonneg x k) (N_pos _).le

section
variable [NeZero b]

lemma digit_le (x : Stripe n b) (k : Fin n) : digit x k ≤ b := by
  have h1 : (x k).1.val < 2 := ZMod.val_lt _
  have h2 := ZMod.val_lt (x k).2
  unfold digit
  exact_mod_cast (show (x k).2.val + (x k).1.val ≤ b by omega)

lemma wide_le (x : Stripe n b) : wide x ≤ b := readout_le _ (digit_le x) (by positivity)

/-- Whole strip ↔ payload letter plus fresh digits. -/
def unpack : Stripe n b ≃ Digit n × (Fin n → ZMod b) :=
  Equiv.ofBijective (fun x => (Digit.floor n (wide x), fun k => (x k).2)) (by
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    refine ⟨?_, ?_⟩
    · rintro ⟨z,r⟩
      let a := readout fun k => ((r k).val : ℝ)
      obtain ⟨d,hd⟩ := binary_exists (z - Digit.floor n a)
      refine ⟨(fun k => (d k, r k)), Prod.ext ?_ rfl⟩
      change Digit.floor n (readout (fun k => (r k).val + ((d k).val : ℝ))) = _
      rw [readout_add, hd, floor_add_toReal]
      exact add_sub_cancel ..
    · simp [Stripe, mul_pow])

end

def stage (x : Stripe n b) (j : ℕ) : ℝ :=
  ∑ i : Fin n, if i.1 < j then digit x i / N (i.1+1) else 0

@[simp] lemma stage_zero (x : Stripe n b) : stage x 0 = 0 := by simp [stage]

@[simp] lemma stage_full (x : Stripe n b) : stage x n = wide x := by
  simp [stage,wide,readout]

lemma stage_step (x : Stripe n b) (i : Fin n) :
    stage x (i.1+1) - stage x i = digit x i / N (i.1+1) := by
  unfold stage
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp
  · intro j _ h
    have : j.1 < i.1+1 ↔ j.1 < i.1 := by omega
    simp only [this, sub_self]
  · simp

lemma stage_scaled [NeZero b] (x : Stripe n b) (j : ℕ) (hj : j ≤ n) (δ : ℝ)
    (hδ : |δ| * b ≤ 1) :
    |N j * δ * (stage x j - stage x (j-1))| ≤ 1 := by
  cases j with
  | zero => simp
  | succ j =>
    let i : Fin n := ⟨j,hj⟩
    change |N (i.1+1)*δ*(stage x (i.1+1)-stage x i)| ≤ 1
    rw [stage_step x i]
    change |N (j+1) * δ * (digit x i / N (j+1))| ≤ 1
    field_simp [(N_pos (j+1)).ne']
    rw [abs_mul, abs_of_nonneg (digit_nonneg x i)]
    exact (mul_le_mul_of_nonneg_left (digit_le _ _) (abs_nonneg δ)).trans hδ

def plan (δ : ℝ) (x : Stripe n b) (j : ℕ) : ℤ :=
  ⌊N j * δ * stage x (j-1)⌋

@[simp] lemma plan_zero (δ : ℝ) (x : Stripe n b) : plan δ x 0 = 0 := by simp [plan]

def inc (δ : ℝ) (x : Stripe n b) (k : Fin n) : ℤ :=
  plan δ x (k.1+1) - 2 * plan δ x k

@[simp] lemma zero_inc (x : Stripe n b) (k : Fin n) : inc 0 x k = 0 := by simp [inc,plan]

lemma inc_prefix (δ : ℝ) {x y : Stripe n b} {k : Fin n}
    (h : ∀ i, i < k → x i = y i) : inc δ x k = inc δ y k := by
  have hs (j : ℕ) (hj : j ≤ k.1+1) : stage x (j-1) = stage y (j-1) := by
    apply Finset.sum_congr rfl
    intro i _
    split
    · unfold digit; rw [h i (by omega)]
    · rfl
  unfold inc plan
  rw [hs _ (le_refl _), hs _ (Nat.le_succ _)]

variable [NeZero b]

lemma plan_close (x : Stripe n b) (j : ℕ) (hj : j ≤ n) {δ : ℝ}
    (hδ : |δ| * b ≤ 1) :
    |(plan δ x j : ℝ) - N j * δ * stage x j| ≤ 2 := by
  unfold plan
  have hf := Int.floor_eq_iff.mp (rfl (a := ⌊N j * δ * stage x (j-1)⌋))
  have hs := abs_le.mp (stage_scaled x j hj δ hδ)
  rw [abs_le]; constructor <;> linarith

lemma inc_bound (x : Stripe n b) {δ : ℝ} (hδ : |δ| * b ≤ 1) (k : Fin n) :
    |inc δ x k| ≤ 5 := by
  have prev := abs_le.mp (plan_close x k k.isLt.le hδ)
  have next : (plan δ x (k.1+1) : ℝ) ≤ N k * 2 * δ * stage x k ∧
      N k * 2 * δ * stage x k < (plan δ x (k.1+1) : ℝ) + 1 := by
    rw [← Int.floor_eq_iff, plan, Nat.succ_sub_one, N_add]
    norm_num [N]
  have hi : |(inc δ x k : ℝ)| ≤ 5 := by
    rw [abs_le, inc]; push_cast
    constructor <;> linarith
  exact_mod_cast hi

lemma readout_inc (x : Stripe n b) {δ : ℝ} (hδ : |δ| * b ≤ 1) :
    |N n * (readout (fun k => (inc δ x k : ℝ)) - δ * wide x)| ≤ 2 := by
  simp only [inc, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  rw [readout_diff (fun j => (plan δ x j : ℝ)), plan_zero, Int.cast_zero, sub_zero,
    mul_sub, mul_div_cancel₀ _ (N_pos _).ne', ← mul_assoc]
  simpa using plan_close x n le_rfl hδ

end Stripe

abbrev Payload (r n : ℕ) := Axis r → Digit n

variable {r : ℕ}

def stripe (u : Panel r n b) (i : Axis r) : Stripe n b := fun k => u k i

section

variable [NeZero b]

def fill : Payload r n × Rear r n b ≃ Panel r n b where
  toFun x k i := Stripe.unpack.symm (x.1 i, fun l => x.2 l i) k
  invFun u := (fun i => (Stripe.unpack (stripe u i)).1,
    fun l i => (Stripe.unpack (stripe u i)).2 l)
  left_inv x := by unfold stripe; simp
  right_inv u := by simp [stripe]

lemma fill_floor (x : Payload r n × Rear r n b) (i : Axis r) :
    Digit.floor n (stripe (fill x) i).wide = x.1 i :=
  congrArg (fun y => y.1 i) (fill.symm_apply_apply x)

lemma fill_snd (x : Payload r n × Rear r n b) (k : Fin n) (i : Axis r) :
    (fill x k i).2 = x.2 k i :=
  congrArg (fun y => y.2 k i) (fill.symm_apply_apply x)

end

structure Shear (b : ℕ) (p : Axis r → Prop) where
  mat : Matrix (Axis r) (Axis r) ℝ
  bound : ∀ i j, |mat i j| * b ≤ 1
  support : ∀ i j, mat i j ≠ 0 → p i ∧ ¬ p j

namespace Shear

variable {p : Axis r → Prop} (s : Shear b p)

def kick (u : Panel r n b) (k : Fin n) (i : Axis r) : ℤ :=
  ∑ j, Stripe.inc (s.mat i j) (stripe u j) k

lemma kick_congr {u v : Panel r n b} {k : Fin n}
    (h : ∀ l, l < k → ∀ j, ¬ p j → u l j = v l j) (i) :
    s.kick u k i = s.kick v k i := by
  unfold kick
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : s.mat i j = 0
  · simp [hij]
  exact Stripe.inc_prefix _ (fun l hl => h l hl j (s.support _ _ hij).2)

lemma kick_src (u : Panel r n b) (k : Fin n) {i} (hi : ¬ p i) :
    s.kick u k i = 0 := by
  unfold kick
  refine Finset.sum_eq_zero fun j _ => ?_
  have hij : s.mat i j = 0 := by_contra fun h => hi (s.support _ _ h).1
  simp [hij]

def move (u : Panel r n b) : Panel r n b :=
  fun k i => u k i + ((0, s.kick u k i) : Digit 1 × ZMod b)

lemma move_src (u : Panel r n b) (k : Fin n) {i} (hi : ¬ p i) :
    s.move u k i = u k i := by simp [move,s.kick_src _ _ hi, ← Prod.zero_eq_mk]

lemma move_iff (d : Fin n → Axis r → Prop)
    (hd : ∀ k i, d k i → ∀ l, l < k → ∀ j, d l j)
    (u v : Panel r n b) :
    (∀ k i, d k i → s.move u k i = s.move v k i) ↔ ∀ k i, d k i → u k i = v k i := by
  constructor <;> intro h k i hki
  · have hk : s.kick u k i = s.kick v k i := s.kick_congr (by
      intro l hl j hj
      rw [← s.move_src u l hj, ← s.move_src v l hj]
      exact h l j (hd k i hki l hl j)) i
    specialize h k i hki
    rw [move, move, hk, add_left_inj] at h
    exact h
  · rw [move, move, h k i hki,
      s.kick_congr (v := v) (fun l hl j _ => h l j (hd k i hki l hl j)) i]

variable [NeZero b]

def perm : Equiv.Perm (Panel r n b) :=
  Equiv.ofBijective s.move (Finite.injective_iff_bijective.mp (by
    intro u v huv
    funext k i
    exact (s.move_iff (fun _ _ => True) (by simp) u v).mp (by rw [huv]; simp) k i trivial))

lemma triangle : Triangle (s.perm (n := n)) := s.move_iff

def rearMap (x : Payload r n) (t : Rear r n b) : Rear r n b :=
  fun k i => t k i + s.kick (fill (x,t)) k i

def rearPerm (x : Payload r n) : Equiv.Perm (Rear r n b) :=
  Equiv.ofBijective (s.rearMap x) (Finite.injective_iff_bijective.mp (by
    intro t w h
    have h' (k) (i) := congrFun (congrFun h k) i
    unfold rearMap at h'
    have he (j) (hj : ¬ p j) : (fun k => t k j) = fun k => w k j := by
      funext k
      simpa [s.kick_src _ _ hj] using h' k j
    funext k i
    specialize h' k i
    rw [s.kick_congr (v := fill (x,w)) (by
      intro l _ j hj
      simp only [fill, Equiv.coe_fn_mk]
      rw [he j hj]), add_left_inj] at h'
    exact h'))

lemma perm_fill (x : Payload r n) (t : Rear r n b) (k) (i) :
    (s.perm (fill (x,t)) k i).2 = s.rearPerm x t k i := by
  change (fill (x,t) k i).2 + (_ : ZMod b) = _
  rw [fill_snd]
  rfl

lemma kick_bound (u : Panel r n b) (k) (i) :
    |s.kick u k i| ≤ ((r:ℤ)+1) * 5 := by
  calc _ ≤ ∑ j : Axis r, |Stripe.inc (s.mat i j) (stripe u j) k| :=
           Finset.abs_sum_le_sum_abs ..
       _ ≤ ∑ _j : Axis r, (5:ℤ) := Finset.sum_le_sum fun j _ => Stripe.inc_bound _ (s.bound i j) _
       _ = _ := by simp [Axis]

lemma readout_kick (u : Panel r n b) (i) :
    |N n * (readout (fun k => (s.kick u k i : ℝ)) -
      ∑ j, s.mat i j * (stripe u j).wide)| ≤ ((r:ℝ)+1) * 2 := by
  unfold kick readout
  simp only [Int.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  simp only [← div_eq_mul_inv]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  rw [show ((r:ℝ)+1) * 2 = ∑ _j : Axis r, (2:ℝ) by simp [Axis]]
  exact Finset.sum_le_sum fun j _ => Stripe.readout_inc _ (s.bound i j)

end Shear
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tile
