module

public import OAI.NumberTheory.RankCircuits.Bose.Atom

/-! # Taps -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bose

open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S A B C K : Type} {W : Finset S → ℝ}
  [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)

namespace Device

variable [CommRing A] [Algebra K A]

/-- A tap supplying all powers of a signal with linear score. -/
@[simps!]
abbrev tap [Monoid B] (s : S) (b : ℝ) (x : B) : Device S B :=
  atom s (fun n : ℕ => b*n) (fun n => x^n)

lemma here_tap (s : S) (b : ℝ) (x : A) : Here s (tap s b x) :=
  here_atom ..

lemma stock_tap (s : S) (b : ℝ) (x : A) : Stock P (tap s b x) := by
  constructor
  · exact here_le (here_pure ..) (here_tap ..) (fun _ => 0) (by simp) (by simp)
  · exact here_le ((here_tap ..).prod (here_tap ..)) (here_tap ..) (fun z => z.1+z.2)
      (by simp [pow_add]) (by simp [mul_add])

omit [Algebra K A] in
lemma tap_map [CommRing B] [Algebra K B] {H : Type*} [FunLike H A B] [MonoidHomClass H A B]
    (f : H) (s : S) (b : ℝ) (x : A) :
    Same P ((tap s b x).map f) (tap s b (f x)) :=
  same_equiv (.refl _) (fun _ _ _ h => h) (fun _ => map_pow f ..) (fun _ => rfl)

lemma tap_weaken (s : S) {a b : ℝ} (hab : a ≤ b) (x : A) :
    Le P (tap s a x) (tap s b x) :=
  here_le (here_tap ..) (here_tap ..) id (by simp)
    (fun _ => mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg _))

lemma tap_mul (s : S) (a b : ℝ) (x y : A) :
    Le P (tap s (a+b) (x*y)) ((tap s a x).prod (tap s b y)) :=
  here_le (here_tap ..) ((here_tap ..).prod (here_tap ..))
    (fun n => (n,n)) (fun _ => mul_pow ..) (fun _ => (add_mul ..).le)

lemma tap_neg_le (s : S) (b : ℝ) (x : A) :
    Le P (tap s b (-x)) (tap s b x) :=
  here_le_mul (here_tap ..) (here_tap ..) id (fun n => (-1)^n)
    (by simp [Algebra.smul_def, ← mul_pow]) (by simp)

lemma tap_neg (s : S) (b : ℝ) (x : A) :
    Same P (tap s b (-x)) (tap s b x) :=
  (tap_neg_le ..).antisymm (by simpa using tap_neg_le P s b (-x))

lemma tap_add (s : S) (b : ℝ) (x y : A) :
    Le P (tap s b (x+y)) ((tap s b x).prod (tap s b y)) := by
  refine here_le_sum (here_tap ..) ((here_tap ..).prod (here_tap ..))
    (fun n j => (j,n-j)) (fun n j => n.choose j) (fun n => Finset.range (n+1)) ?_ ?_
  · intro n
    simp [Algebra.smul_def, add_pow,mul_comm]
  · intro n j hj _
    rw [Finset.mem_range] at hj
    change _ ≤ b*j+b*(n-j : ℕ)
    rw [← mul_add, ← Nat.cast_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp hj)]
    exact add_le_of_nonpos_right (Real.log_nonpos (v.nonneg _) (P.ultra.apply_natCast_le_one (by simp) (map_one _)))

lemma tap_sub (s : S) (b : ℝ) (x y : A) :
    Le P (tap s b (x-y)) ((tap s b x).prod (tap s b y)) := by
  rw [sub_eq_add_neg]
  exact (tap_add ..).trans ((tap_neg ..).le.prod_right _)

lemma tap_pow_recover (s : S) (a b : ℝ) (x : A) {k : ℕ} (hk : 0 < k) :
    Le P (tap s a x)
      (((tap s (k*a) (x^k)).prod (tap s b x)).bonus (|a-b| * k)) := by
  refine here_le (here_tap ..) (((here_tap ..).prod (here_tap ..)).bonus _)
    (fun n => (n/k,n%k)) ?_ ?_
  · simp [← pow_mul, ← pow_add, Nat.div_add_mod]
  · intro n
    change a*n ≤ k*a*(n/k : ℕ) + b*(n%k : ℕ) + _

    have h := mul_le_mul (le_abs_self (a-b))
      (Nat.cast_le (α:=ℝ) |>.mpr (Nat.mod_lt n hk).le)
      (Nat.cast_nonneg _) (abs_nonneg _)
    conv_lhs => rw [← Nat.div_add_mod n k, Nat.cast_add, Nat.cast_mul]
    linarith

end Device
