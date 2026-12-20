module

public import OAI.NumberTheory.RankCircuits.Modular.Comparison
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Binary magnitude bounds for modular comparison
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Modular

open OAI.NumberTheory.Transcendence.Tensor

variable {k l b : ℕ} {x y : ℚ} {ι : Type*}

/-- Value is an integer. -/
def Whole (x : ℚ) : Prop := ∃ z : ℤ, x = z

namespace Whole

lemma zero : Whole 0 := ⟨0, by simp⟩
lemma one : Whole 1 := ⟨1, by simp⟩
lemma natCast (n : ℕ) : Whole n := ⟨n, by simp⟩
lemma two_pow (k : ℕ) : Whole (2 ^ k) := ⟨2 ^ k, by simp⟩

lemma add (hx : Whole x) (hy : Whole y) : Whole (x + y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a+b, by simp⟩

lemma sub (hx : Whole x) (hy : Whole y) : Whole (x - y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a-b, by simp⟩

lemma mul (hx : Whole x) (hy : Whole y) : Whole (x * y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a*b, by simp⟩

lemma sum {s : Finset ι} {f : ι → ℚ} (hf : ∀ i ∈ s, Whole (f i)) :
    Whole (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (by simp)).add (ih fun i h => hf i (by simp [h]))

lemma prod {s : Finset ι} {f : ι → ℚ} (hf : ∀ i ∈ s, Whole (f i)) :
    Whole (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (by simp)).mul (ih fun i h => hf i (by simp [h]))

lemma clear [Finite ι] (f : ι → ℚ) : ∃ d : ℕ, 0 < d ∧ ∀ i, Whole (f i * d) := by
  let := Fintype.ofFinite ι
  refine ⟨∏ i, (f i).den, Finset.prod_pos (fun _ _ => Rat.den_pos _), fun i => ?_⟩
  obtain ⟨d,e⟩ := Finset.dvd_prod_of_mem (fun j => (f j).den) (Finset.mem_univ i)
  rw [e, Nat.cast_mul, ← mul_assoc, (f i).mul_den_eq_num]
  exact ⟨(f i).num * d, by simp⟩

lemma relax (hx : Whole (x * 2 ^ k)) (h : k ≤ l) : Whole (x * 2 ^ l) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, ← mul_assoc]
  exact hx.mul (two_pow l)

lemma small (hx : Whole x) (h : |x| ≤ 2 ^ k) : Small k x :=
  ⟨h, hx.mul (two_pow k)⟩

end Whole

lemma abs_sum_bound {s : Finset ι} {f : ι → ℚ} {a : ℚ}
    (hf : ∀ i ∈ s, |f i| ≤ a) (ha : 0 ≤ a)
    (hs : s.card ≤ 2 ^ k) :
    |∑ i ∈ s, f i| ≤ 2 ^ k * a := by
  apply (Finset.abs_sum_le_sum_abs f s).trans
  apply (Finset.sum_le_card_nsmul _ _ _ hf).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) ha

lemma abs_prod_bound {s : Finset ι} {f : ι → ℚ}
    (hf : ∀ i ∈ s, |f i| ≤ 2 ^ k) :
    |∏ i ∈ s, f i| ≤ 2 ^ (k * s.card) := by
  rw [Finset.abs_prod, pow_mul, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hf

lemma abs_tpow_bound {X : Type} {f : X → ℚ} (hf : ∀ x, |f x| ≤ 2 ^ k)
    {n : ℕ} (x : Fin n → X) :
    |tpow f n x| ≤ 2 ^ (k * n) :=
  (abs_prod_bound (f := fun i => f (x i)) (s := Finset.univ)
    fun _ _ => hf _).trans (by simp)

lemma bound_exists [Finite ι] (f : ι → ℚ) : ∃ k : ℕ, ∀ i, |f i| ≤ 2 ^ k := by
  let := Fintype.ofFinite ι
  obtain ⟨k,h⟩ := pow_unbounded_of_one_lt (∑ i, |f i|) one_lt_two
  exact ⟨k, fun i => (Finset.single_le_sum (f := fun j => |f j|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans h.le⟩

namespace Small

lemma whole (hx : Small k x) : Whole (x * 2 ^ k) := hx.2

lemma zero : Small k 0 := Whole.zero.small (by rw [abs_zero]; positivity)

lemma one : Small k 1 := Whole.one.small (by rw [abs_one]; exact one_le_pow₀ one_le_two)

lemma mono (hx : Small k x) (h : k ≤ l) : Small l x :=
  ⟨hx.1.trans (pow_le_pow_right₀ one_le_two h), hx.whole.relax h⟩

lemma mul (hx : Small k x) (hy : Small l y) : Small (k+l) (x*y) := by
  constructor
  · rw [abs_mul, pow_add]
    exact mul_le_mul hx.1 hy.1 (abs_nonneg _) (by positivity)
  · rw [pow_add, mul_mul_mul_comm]
    exact hx.whole.mul hy.whole

lemma sum {s : Finset ι} {f : ι → ℚ} (hf : ∀ i ∈ s, Small k (f i))
    (hs : s.card ≤ 2 ^ b) : Small (k+b) (∑ i ∈ s, f i) := by
  constructor
  · rw [pow_add, mul_comm]
    exact abs_sum_bound (fun i h => (hf i h).1) (by positivity) hs
  · rw [Finset.sum_mul]
    exact Whole.sum fun i h => (hf i h).whole.relax (by omega)

lemma prod {s : Finset ι} {f : ι → ℚ} (hf : ∀ i ∈ s, Small k (f i)) :
    Small (k * s.card) (∏ i ∈ s, f i) := by
  refine ⟨abs_prod_bound (fun i h => (hf i h).1), ?_⟩
  rw [pow_mul, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Whole.prod fun i h => (hf i h).whole

lemma round_unit (b : ℕ) (h₀ : 0 ≤ x) (h₁ : x ≤ 1) :
    ∃ y : ℚ, Small b y ∧ |x - y| ≤ (2 ^ b)⁻¹ := by
  have p : 0 < (2:ℚ) ^ b := by positivity
  let y : ℚ := ⌊x * 2 ^ b⌋ / (2 ^ b : ℚ)
  have e : y * 2 ^ b = ⌊x * 2 ^ b⌋ := div_mul_cancel₀ _ p.ne'
  have yle : y ≤ x := (div_le_iff₀ p).mpr (Int.floor_le _)
  have yp : 0 ≤ y := div_nonneg
      (Int.cast_nonneg (Int.floor_nonneg.mpr (mul_nonneg h₀ p.le))) p.le
  refine ⟨y, ⟨?_, _, e⟩, ?_⟩
  · rw [abs_of_nonneg yp]
    exact yle.trans (h₁.trans (one_le_pow₀ one_le_two))
  rw [abs_of_nonneg (sub_nonneg.mpr yle), ← one_div, le_div_iff₀ p,
    sub_mul, e, sub_le_iff_le_add']
  exact (Int.lt_floor_add_one _).le

lemma exists_forall [Finite ι] {f : ι → ℚ} (hf : ∀ i, Whole (f i)) :
    ∃ k, ∀ i, Small k (f i) := by
  obtain ⟨k,h⟩ := bound_exists f
  exact ⟨k, fun i => (hf i).small (h i)⟩

lemma pow_entries {X : Type} {f : X → ℚ} (hf : ∀ x, Small k (f x))
    {n : ℕ} (x : Fin n → X) :
    Small (k * n) (tpow f n x) := by
  simpa using prod (f := fun i => f (x i)) (s := Finset.univ) (fun i _ => hf _)

end Small

lemma cancel_weight (k b : ℕ) :
    (2:ℚ) ^ k * (2 ^ (b+k))⁻¹ = (2 ^ b)⁻¹ := by
  rw [pow_add, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

lemma abs_mul_tiny (hx : |x| ≤ 2 ^ k) (hy : |y| ≤ (2 ^ (b+k))⁻¹) :
    |x * y| ≤ (2 ^ b)⁻¹ := by
  rw [abs_mul, ← cancel_weight k]
  exact mul_le_mul hx hy (abs_nonneg _) (by positivity)

namespace Error

lemma of_abs (hx : |x| ≤ (2 ^ b)⁻¹) : Error b x :=
  ⟨0, by simpa⟩

lemma zero : Error b 0 := of_abs (by rw [abs_zero]; positivity)

lemma mul_left (hx : Small k x) (hy : Error (b+k) y) : Error b (x*y) := by
  obtain ⟨a,ha⟩ := hx.2
  obtain ⟨z,hz⟩ := hy
  refine ⟨a*z, ?_⟩
  rw [Int.cast_mul, ← ha, mul_assoc, mul_left_comm, ← mul_sub, ← mul_assoc, ← pow_add]
  exact abs_mul_tiny hx.1 hz

lemma mono (hx : Error k x) (h : b ≤ k) : Error b x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  simpa using mul_left Small.one hx

lemma add (hx : Error (b+1) x) (hy : Error (b+1) y) : Error b (x+y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨z,hz⟩ := hy
  refine ⟨2 * (a+z), ?_⟩
  rw [Int.cast_mul, Int.cast_ofNat, Int.cast_add, ← mul_assoc, ← pow_succ, mul_add,
    add_sub_add_comm, ← cancel_weight 1 b, pow_one, two_mul]
  exact (abs_add_le ..).trans (add_le_add ha hz)

lemma sum [Fintype ι] {f : ι → ℚ} (hf : ∀ i, Error (b+k) (f i))
    (hc : Fintype.card ι ≤ 2 ^ k) : Error b (∑ i, f i) := by
  obtain ⟨z,hz⟩ := Classical.axiomOfChoice hf
  refine ⟨2^k * ∑ i, z i, ?_⟩
  rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_sum, ← mul_assoc,
    ← pow_add, Finset.mul_sum, ← Finset.sum_sub_distrib, ← cancel_weight k b]
  exact abs_sum_bound (fun i _ => hz i) (by positivity) (by simpa)

end Error
end OAI.NumberTheory.RankCircuits.Modular
