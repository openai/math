module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Towers of exponentials

Elementary bookkeeping for fixed-height towers of exponentials
`Real.exp^[n] x`.

* `ExpTower`: basic inequalities about fixed heights.
* `ExpBound B f`: some height suffices to bound `|f|` by a tower
  over the nonnegative part of `B`.

Used for quantitative conclusions in paper 1.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence

open Real

namespace ExpTower

variable {x y z : ℝ} {m n : ℕ}

lemma self_le_exp (x : ℝ) : x ≤ exp x :=
  (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp x)

lemma mono_height (x : ℝ) : Monotone (fun n => exp^[n] x) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [Function.iterate_succ_apply']
  exact self_le_exp _

lemma mono (hm : m ≤ n) (hx : x ≤ y) : exp^[m] x ≤ exp^[n] y :=
  (mono_height x hm).trans (exp_monotone.iterate n hx)

lemma self_le (x : ℝ) (n : ℕ) : x ≤ exp^[n] x :=
  mono_height x (Nat.zero_le n)

lemma exp_le (x : ℝ) (hn : 1 ≤ n) : exp x ≤ exp^[n] x :=
  mono_height x hn

lemma add_height_le (x : ℝ) (n : ℕ) : x + n ≤ exp^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, ← add_assoc]
    exact (add_le_add_left ih _).trans (add_one_le_exp _)

lemma height_le (hx : 0 ≤ x) (n : ℕ) : (n:ℝ) ≤ exp^[n] x :=
  (le_add_of_nonneg_left hx).trans (add_height_le x n)

lemma nonneg (hx : 0 ≤ x) (n : ℕ) : 0 ≤ exp^[n] x :=
  hx.trans (self_le x n)

/-- Two summands cost one additional exponential. -/
lemma add_le (hx : x ≤ exp^[n] z) (hy : y ≤ exp^[n] z) :
    x + y ≤ exp^[n+1] z := by
  rw [Function.iterate_succ_apply']
  exact (add_le_add hx hy).trans (by rw [← two_mul]; exact Real.two_mul_le_exp)

lemma sq_le_exp (hx : 0 ≤ x) : x ^ 2 ≤ exp x := by
  have h : x ≤ exp (x / 2) :=
    le_trans (mul_div_cancel₀ x (by norm_num : (2:ℝ) ≠ 0)).symm.le Real.two_mul_le_exp
  calc
    _ ≤ exp (x / 2) ^ 2 := pow_le_pow_left₀ hx h 2
    _ = _ := by rw [sq, ← exp_add, add_halves]

/-- Likewise for factors. -/
lemma mul_le (hy' : 0 ≤ y) (hx : x ≤ exp^[n] z) (hy : y ≤ exp^[n] z) :
    x * y ≤ exp^[n+1] z := by
  rw [Function.iterate_succ_apply']
  have h := hy'.trans hy
  exact (mul_le_mul hx hy hy' h).trans (by rw [← sq]; exact sq_le_exp h)

/-- The powering operation costs two additional exponentials. -/
lemma rpow_le (hx' : 0 ≤ x) (hy' : 0 ≤ y) (hx : x ≤ exp^[n] z) (hy : y ≤ exp^[n] z) :
    x ^ y ≤ exp^[n+2] z := by
  rw [Function.iterate_succ_apply']
  refine (rpow_le_rpow hx' (self_le_exp _) hy').trans ?_
  rw [← exp_mul]
  exact exp_monotone (mul_le hy' hx hy)

lemma pow_le (hx' : 0 ≤ x) (hx : x ≤ exp^[n] z) (hm : m ≤ exp^[n] z) :
    x ^ m ≤ exp^[n+2] z := by
  simpa using rpow_le hx' (by positivity) hx hm

lemma ceil_le (hx : x ≤ exp^[n] z) : (⌈x⌉₊:ℝ) ≤ exp^[n+1] z := by
  rw [Function.iterate_succ_apply']
  rcases le_total 0 x with h|h
  · exact (Nat.ceil_lt_add_one h).le.trans ((add_one_le_exp _).trans (exp_monotone hx))
  · rw [Nat.ceil_eq_zero.mpr h, Nat.cast_zero]
    exact exp_nonneg _

lemma factorial_le (hm : m ≤ exp^[n] z) :
    (m.factorial:ℝ) ≤ exp^[n+2] z :=
  calc
    _ ≤ (m:ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
    _ ≤ _ := pow_le (by positivity) hm hm

end ExpTower

variable {α β : Type*}

/-- Absolute bound with a fixed tower over (the positive part of) a parameter. -/
def ExpBound (B f : α → ℝ) : Prop :=
  ∃ h : ℕ, ∀ x, |f x| ≤ exp^[h] (max (B x) 0)

namespace ExpBound

variable {B B' f g : α → ℝ}

lemma of_abs (hg : ExpBound B g) (h : ∀ x, |f x| ≤ |g x|) : ExpBound B f := by
  obtain ⟨n, hn⟩ := hg
  exact ⟨n, fun x => (h x).trans (hn x)⟩

lemma of_le (hg : ExpBound B g) (hf : ∀ x, 0 ≤ f x) (h : ∀ x, f x ≤ g x) :
    ExpBound B f := by
  refine hg.of_abs (fun x => ?_)
  rw [abs_of_nonneg (hf x)]
  exact (h x).trans (le_abs_self _)

lemma of_nat_le (hg : ExpBound B g) {f : α → ℕ} (h : ∀ x, f x ≤ g x) :
    ExpBound B (fun x => f x) :=
  hg.of_le (fun _ => Nat.cast_nonneg _) h

lemma posPart (B : α → ℝ) : ExpBound B (fun x => max (B x) 0) :=
  ⟨0, fun _ => (abs_of_nonneg (le_max_right _ _)).le⟩

lemma self (h : ∀ x, 0 ≤ B x) : ExpBound B B :=
  (posPart B).of_le h fun _ => le_max_left _ _

lemma self_nat (B : α → ℕ) : ExpBound (fun x => B x) (fun x => B x) :=
  self (fun x => Nat.cast_nonneg (B x))

lemma mono (hf : ExpBound B f) (h : ∀ x, B x ≤ B' x) : ExpBound B' f := by
  obtain ⟨n, hn⟩ := hf
  exact ⟨n, fun x => (hn x).trans (exp_monotone.iterate n (max_le_max (h x) le_rfl))⟩

lemma trans (hb : ExpBound B B') (hf : ExpBound B' f) : ExpBound B f := by
  obtain ⟨m, hm⟩ := hb
  obtain ⟨n, hn⟩ := hf
  refine ⟨n+m, fun x => (hn x).trans ?_⟩
  rw [Function.iterate_add_apply]
  exact exp_monotone.iterate n
    ((max_le (le_abs_self _) (abs_nonneg _)).trans (hm x))

lemma comp (hf : ExpBound B f) (u : β → α) :
    ExpBound (B ∘ u) (f ∘ u) := by
  obtain ⟨n, hn⟩ := hf
  exact ⟨n, fun x => hn (u x)⟩

lemma bound (hf : ExpBound B f) (h : ∀ x, 0 ≤ B x) :
    ∃ n : ℕ, ∀ x, f x ≤ exp^[n] (B x) := by
  obtain ⟨n, hn⟩ := hf
  refine ⟨n, fun x => ?_⟩
  have := (le_abs_self _).trans (hn x)
  rwa [max_eq_left (h x)] at this

lemma both (hf : ExpBound B f) (hg : ExpBound B g) :
    ∃ n : ℕ, ∀ x, |f x| ≤ exp^[n] (max (B x) 0) ∧ |g x| ≤ exp^[n] (max (B x) 0) := by
  obtain ⟨m, hm⟩ := hf
  obtain ⟨n, hn⟩ := hg
  exact ⟨max m n, fun x => ⟨(hm x).trans (ExpTower.mono_height _ (le_max_left ..)),
    (hn x).trans (ExpTower.mono_height _ (le_max_right ..))⟩⟩

lemma const (c : ℝ) : ExpBound B (fun _ => c) :=
  ⟨⌈|c|⌉₊, fun _ => (Nat.le_ceil _).trans (ExpTower.height_le (le_max_right ..) _)⟩

lemma either (hf : ExpBound B f) (hg : ExpBound B g) {u : α → ℝ}
    (hu : ∀ x, u x = f x ∨ u x = g x) :
    ExpBound B u := by
  obtain ⟨n, h⟩ := hf.both hg
  refine ⟨n, fun x => ?_⟩
  rcases hu x with e|e
  · exact e.symm ▸ (h x).1
  · exact e.symm ▸ (h x).2

lemma add (hf : ExpBound B f) (hg : ExpBound B g) :
    ExpBound B (fun x => f x + g x) := by
  obtain ⟨n, h⟩ := hf.both hg
  exact ⟨n+1, fun x => (abs_add_le ..).trans (ExpTower.add_le (h x).1 (h x).2)⟩

lemma neg (hf : ExpBound B f) : ExpBound B (fun x => -f x) :=
  hf.of_abs fun _ => (abs_neg _).le

lemma sub (hf : ExpBound B f) (hg : ExpBound B g) :
    ExpBound B (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma mul (hf : ExpBound B f) (hg : ExpBound B g) :
    ExpBound B (fun x => f x * g x) := by
  obtain ⟨n, h⟩ := hf.both hg
  exact ⟨n+1, fun x => (abs_mul ..).le.trans
    (ExpTower.mul_le (abs_nonneg _) (h x).1 (h x).2)⟩

lemma ceil (hf : ExpBound B f) :
    ExpBound B (fun x => ⌈f x⌉₊) := by
  obtain ⟨n, h⟩ := hf
  refine ⟨n+1, fun x => ?_⟩
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact ExpTower.ceil_le ((le_abs_self _).trans (h x))

lemma tower (hf : ExpBound B f) (m : ℕ) :
    ExpBound B (fun x => exp^[m] (f x)) := by
  obtain ⟨n, h⟩ := hf
  refine ⟨m+n, fun x => ?_⟩
  rw [Function.iterate_add_apply]
  cases m with
  | zero => exact h x
  | succ k =>
    have hx : 0 ≤ exp^[k+1] (f x) := by
      rw [Function.iterate_succ_apply']
      exact exp_nonneg _
    rw [abs_of_nonneg hx]
    exact exp_monotone.iterate _ ((le_abs_self _).trans (h x))

lemma exp (hf : ExpBound B f) : ExpBound B (fun x => Real.exp (f x)) :=
  hf.tower 1

lemma abs (hf : ExpBound B f) : ExpBound B (fun x => |f x|) :=
  hf.of_abs fun _ => (abs_abs _).le

lemma pow (hf : ExpBound B f) {g : α → ℕ} (hg : ExpBound B (fun x => g x)) :
    ExpBound B (fun x => f x ^ g x) := by
  obtain ⟨n, h⟩ := hf.both hg
  exact ⟨n+2, fun x => (abs_pow ..).le.trans
    (ExpTower.pow_le (abs_nonneg _) (h x).1 ((le_abs_self _).trans (h x).2))⟩

lemma pow_const (hf : ExpBound B f) (n : ℕ) :
    ExpBound B (fun x => f x ^ n) :=
  hf.pow (const _)

lemma rpow (hf : ExpBound B f) (hg : ExpBound B g)
    (hf' : ∀ x, 0 ≤ f x) (hg' : ∀ x, 0 ≤ g x) :
    ExpBound B (fun x => f x ^ g x) := by
  obtain ⟨n, h⟩ := hf.both hg
  exact ⟨n+2, fun x => (abs_rpow_of_nonneg (hf' x)).le.trans
    (ExpTower.rpow_le (abs_nonneg _) (hg' x) (h x).1 ((le_abs_self _).trans (h x).2))⟩

lemma min (hf : ExpBound B f) (hg : ExpBound B g) :
    ExpBound B (fun x => min (f x) (g x)) :=
  hf.either hg fun _ => min_choice _ _

lemma max (hf : ExpBound B f) (hg : ExpBound B g) :
    ExpBound B (fun x => max (f x) (g x)) :=
  hf.either hg fun _ => max_choice _ _

section
variable {f g : α → ℕ}

lemma nat_mono (hg : ExpBound B (fun x => g x)) (h : ∀ x, f x ≤ g x) :
    ExpBound B (fun x => f x) :=
  hg.of_nat_le fun x => Nat.cast_le.mpr (h x)

lemma factorial (hf : ExpBound B (fun x => f x)) :
    ExpBound B (fun x => (f x).factorial) := by
  obtain ⟨n, hn⟩ := hf
  refine ⟨n+2, fun x => ?_⟩
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact ExpTower.factorial_le ((le_abs_self _).trans (hn x))

lemma nat_add (hf : ExpBound B (fun x => f x)) (hg : ExpBound B (fun x => g x)) :
    ExpBound B (fun x => (f x + g x : ℕ)) := by
  simp_rw [Nat.cast_add]
  exact hf.add hg

lemma nat_mul (hf : ExpBound B (fun x => f x)) (hg : ExpBound B (fun x => g x)) :
    ExpBound B (fun x => (f x * g x : ℕ)) := by
  simp_rw [Nat.cast_mul]
  exact hf.mul hg

lemma nat_max (hf : ExpBound B (fun x => f x)) (hg : ExpBound B (fun x => g x)) :
    ExpBound B (fun x => (Max.max (f x) (g x) : ℕ)) := by
  simp_rw [Nat.cast_max]
  exact hf.max hg

lemma nat_pow (hf : ExpBound B (fun x => f x)) (hg : ExpBound B (fun x => g x)) :
    ExpBound B (fun x => (f x ^ g x : ℕ)) := by
  simp_rw [Nat.cast_pow]
  exact hf.pow hg

lemma nat_const (n : ℕ) : ExpBound B (fun _ => n) :=
  const _

lemma nat_pow_const (hf : ExpBound B (fun x => f x)) (n : ℕ) :
    ExpBound B (fun x => (f x ^ n : ℕ)) :=
  hf.nat_pow (nat_const n)

end

end ExpBound
end OAI.NumberTheory.Transcendence
