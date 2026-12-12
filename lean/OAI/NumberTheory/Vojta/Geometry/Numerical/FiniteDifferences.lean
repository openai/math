module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring

/-!
# Finite differences

Elementary device for using (eventual) Hilbert functions without
setting up multivariate Hilbert polynomials.
-/

@[expose] public section

namespace OAI.NumberTheory.Vojta.Geometry.Numerical

open Filter

/-- Eventual constant value of the d-fold (backward) finite difference.
See also `fwdDiff` in mathlib. -/
def Leading : ℕ → (ℤ → ℤ) → ℤ → Prop
  | 0, f, c => ∀ᶠ n in atTop, f n = c
  | d+1, f, c => Leading d (fun n => f n - f (n-1)) c

namespace Leading

variable {d : ℕ} {f g : ℤ → ℤ} {a b : ℤ}

lemma succ : Leading (d+1) f a ↔ Leading d (fun n => f n - f (n-1)) a := .rfl

lemma unique (h : Leading d f a) (g : Leading d f b) : a = b := by
  induction d generalizing f with
  | zero =>
    rw [Leading] at h g
    obtain ⟨_, ha, hb⟩ := (h.and g).exists
    exact ha.symm.trans hb
  | succ d ih => exact ih (succ.mp h) (succ.mp g)

lemma congr (h : Leading d f a) (e : ∀ᶠ n in atTop, f n = g n) : Leading d g a := by
  induction d generalizing f g with
  | zero =>
    rw [Leading] at h ⊢
    filter_upwards [h, e] with i hi he using he.symm.trans hi
  | succ d ih =>
    refine succ.mpr (ih (succ.mp h) ?_)
    obtain ⟨n, hn⟩ := eventually_atTop.mp e
    filter_upwards [eventually_ge_atTop (n+1)] with i hi
    rw [hn i (by omega), hn _ (by omega)]

lemma shift (h : Leading d f a) (k : ℤ) : Leading d (fun n => f (n+k)) a := by
  induction d generalizing f with
  | zero =>
    rw [Leading] at h ⊢
    obtain ⟨m, hm⟩ := eventually_atTop.mp h
    filter_upwards [eventually_ge_atTop (m-k)] with i hi
    exact hm _ (by omega)
  | succ d ih =>
    refine succ.mpr ((ih (succ.mp h)).congr (Eventually.of_forall fun n => ?_))
    rw [show n+k-1 = n-1+k by omega]

lemma add (h : Leading d f a) (k : Leading d g b) :
    Leading d (fun n => f n + g n) (a+b) := by
  induction d generalizing f g with
  | zero =>
    rw [Leading] at h k ⊢
    filter_upwards [h, k] with _ hi hj
    rw [hi, hj]
  | succ d ih =>
    refine succ.mpr ((ih (succ.mp h) (succ.mp k)).congr (Eventually.of_forall fun _ => ?_))
    omega

lemma mul (h : Leading d f a) (c : ℤ) : Leading d (fun n => c * f n) (c*a) := by
  induction d generalizing f with
  | zero =>
    rw [Leading] at h ⊢
    filter_upwards [h] with _ hi
    rw [hi]
  | succ d ih =>
    refine succ.mpr ((ih (succ.mp h)).congr (Eventually.of_forall fun _ => ?_))
    rw [mul_sub]

lemma sub (h : Leading d f a) (k : Leading d g b) :
    Leading d (fun n => f n - g n) (a-b) := by
  simpa [sub_eq_add_neg] using h.add (k.mul (-1))

lemma zero (d : ℕ) : Leading d (fun _ => 0) 0 := by
  induction d with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ d ih => simpa [succ] using ih

lemma comp_mul_zero (h : Leading d f 0) {c : ℤ} (hc : 0 < c) :
    Leading d (fun n => f (c*n)) 0 := by
  induction d generalizing f with
  | zero =>
    rw [Leading] at h ⊢
    obtain ⟨m, hm⟩ := eventually_atTop.mp h
    filter_upwards [eventually_ge_atTop m, eventually_ge_atTop 0] with n hn hn'
    exact hm _ (le_trans hn (le_mul_of_one_le_left hn' (by omega)))
  | succ d ih =>
    have aux (m : ℤ) (hm : 0 ≤ m) : Leading d (fun n => f n - f (n-m)) 0 := by
      induction m, hm using Int.leInduction with
      | base => simpa using zero d
      | succ m hm hj =>
        rw [← zero_add (0 : ℤ)]
        refine (hj.add ((succ.mp h).shift (-m))).congr (Eventually.of_forall fun n => ?_)
        rw [show n + -m = n-m by omega, show n-m-1 = n-(m+1) by omega]
        omega
    refine succ.mpr ((ih (aux c hc.le)).congr (Eventually.of_forall fun n => ?_))
    rw [mul_sub, mul_one]

lemma eventually_pos (h : Leading d f a) (ha : 0 < a) :
    ∀ᶠ n in atTop, 0 < f n := by
  induction d generalizing f with
  | zero =>
    rw [Leading] at h
    filter_upwards [h] with _ he
    exact ha.trans_eq he.symm
  | succ d ih =>
    obtain ⟨m, hm⟩ := eventually_atTop.mp (ih (succ.mp h))
    filter_upwards [eventually_ge_atTop m, eventually_ge_atTop (m-f m+1)] with n hn hn'
    suffices f m + (n-m) ≤ f n by omega
    clear hn'
    induction n, hn using Int.leInduction with
    | base => omega
    | succ n hn hn' =>
      have := hm (n+1) (by omega)
      rw [add_sub_cancel_right] at this
      omega

lemma nonneg (h : Leading d f a) (hf : ∀ᶠ n in atTop, 0 ≤ f n) : 0 ≤ a := by
  by_contra! ha
  obtain ⟨n, hn, hp⟩ := (hf.and ((h.mul (-1)).eventually_pos (by omega))).exists
  omega

end Leading

/-- Binomial upper bound. -/
def box (d : ℕ) (n : ℤ) : ℤ := (n+d).toNat.choose d

@[simp] lemma box_zero (n : ℤ) : box 0 n = 1 := by simp [box]

variable {n : ℤ}

lemma box_neg (d : ℕ) (hn : n < 0) : box (d+1) n = 0 := by
  unfold box
  rw [Nat.choose_eq_zero_of_lt (by omega)]
  rfl

lemma box_step (d : ℕ) (hn : 0 ≤ n) :
    box (d+1) n = box (d+1) (n-1) + box d n := by
  unfold box
  rw [show n-1+↑(d+1) = n+d by omega,
    show (n+↑(d+1)).toNat = (n+d).toNat + 1 by omega,
    Nat.choose, Nat.cast_add, add_comm]

lemma box_mono (d : ℕ) : Monotone (box d) := by
  intro n m h
  exact Int.ofNat_le.mpr (Nat.choose_le_choose d (by omega))

lemma box_leading (d : ℕ) : Leading d (box d) 1 := by
  induction d with
  | zero => exact Eventually.of_forall box_zero
  | succ d ih =>
    refine Leading.succ.mpr (ih.congr ?_)
    filter_upwards [eventually_ge_atTop 0] with n hn
    rw [box_step d hn]
    omega

lemma box_jump (d : ℕ) (m : ℤ) (hm : 0 ≤ m) (hn : 0 ≤ n) :
    m * box d n ≤ box (d+1) (n+m) - box (d+1) n := by
  induction m, hm using Int.leInduction with
  | base => simp
  | succ m hm ih =>
    rw [add_mul, one_mul, ← add_assoc, box_step d (by omega), add_sub_cancel_right]
    have := box_mono d (show n ≤ n+m+1 by omega)
    omega

/-- Telescoping estimate used to absorb numerical equivalence.
At step j the resource has nominal degree n = k + m*(k-j),
so its allowable one-step loss is a dimension-d estimate.
It is covered by reserve equal to a (d+1)-dimensional box
at n+m. -/
lemma survives_loss {d : ℕ} {m v : ℤ} {h : ℤ → ℤ} (g : ℤ → ℤ → ℤ)
    (hm : 0 ≤ m) (hv : 0 < v) (hl : Leading (d+1) h v)
    (base : ∀ k, g k 0 = h ((m+1)*k))
    (loss : ∀ k j, g k j - g k (j+1) ≤ m * v * box d ((m+1)*k-m*j)) :
    ∀ᶠ k in atTop, 0 < g k k := by
  let reserve (n : ℤ) := v * box (d+1) (n + m)
  have hr : Leading (d+1) reserve v := by
    simpa [reserve] using ((box_leading (d+1)).shift m).mul v
  have hs : Leading (d+1) (fun n => h n - reserve n) 0 := by simpa using hl.sub hr
  have pos := ((hs.comp_mul_zero (show 0 < m+1 by omega)).add hr).eventually_pos (by omega)
  filter_upwards [eventually_ge_atTop 0, pos] with k hk hp
  have aux (j : ℤ) (hj : 0 ≤ j) (hjk : j ≤ k) :
      h ((m+1)*k) - reserve ((m+1)*k) ≤ g k j - reserve ((m+1)*k-m*j) := by
    induction j, hj using Int.leInduction with
    | base => simp [base]
    | succ j hj ih =>
      refine (ih (by omega)).trans ?_
      have step := (loss k j).trans (show _ ≤ reserve ((m+1)*k-m*j)
          - reserve ((m+1)*k-m*(j+1)) by
        unfold reserve
        rw [← mul_sub, mul_comm m v, mul_assoc,
          show (m+1)*k - m*(j+1)+m = (m+1)*k - m*j by ring]
        apply mul_le_mul_of_nonneg_left _ hv.le
        refine box_jump d m hm ?_
        have := mul_le_mul_of_nonneg_left (show j ≤ k by omega) hm
        rw [add_mul, one_mul]
        omega)
      omega
  have final := aux k hk le_rfl
  rw [show (m+1)*k-m*k = k by ring] at final
  omega

end OAI.NumberTheory.Vojta.Geometry.Numerical
