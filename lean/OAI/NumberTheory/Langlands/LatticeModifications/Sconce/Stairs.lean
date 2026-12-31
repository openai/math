module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lower
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Summing secants from below

A bound on any secant (with the density at any smaller argument)
is enough for the polynomial lower bound on the whole function.
No continuity assumed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sconce

open Filter Topology

variable {d : ℕ} {j K : ℝ}

private lemma power {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    y ^ (d+1) - x ^ (d+1) ≤ (y - x) * y ^ d * (d+1 : ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := mul_le_mul_of_nonneg_left ih (hx.trans h)
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h (d+1)) (sub_nonneg.mpr h)
    push_cast
    simp only [pow_succ] at h1 h2 ⊢
    linarith only [h1,h2]

lemma stairs (jp : 0 < j) (kp : 0 ≤ K) (f : ℝ → ℝ) (lo : ∀ x, 0 ≤ f x)
    (sec : ∀ a b c : ℝ, 0 < a → a < b → b < c → c ≤ j →
      (c-b) * (K * a^d) ≤ f c - f b) :
    K * j ^ (d+1) / (d+1 : ℝ) ≤ f j := by
  have go (h : ℝ) (hp : 0 < h) (n : ℕ) (c : ℝ)
      (hc : 2*h ≤ c) (cj : c ≤ j) (le : c ≤ (n+2 : ℝ)*h) :
      K * (c-2*h) ^ (d+1) ≤ f c * (d+1 : ℝ) := by
    induction n generalizing c with
    | zero =>
      have : c - 2*h = 0 := by push_cast at le; linarith
      rw [this,zero_pow (by omega),mul_zero]
      exact mul_nonneg (lo c) (by positivity)
    | succ n ih =>

      rcases hc.eq_or_lt with e|e
      · rw [← e, sub_self, zero_pow (by omega), mul_zero]
        exact mul_nonneg (lo _) (by positivity)
      let b := max (2*h) (c-h)
      have lb : 2*h ≤ b := le_max_left ..
      have bc : b < c := max_lt e (by linarith)
      have ab : c-2*h < b := lt_of_lt_of_le (by linarith : c-2*h < c-h) (le_max_right ..)
      have bn : b ≤ (n+2 : ℝ)*h := by
        push_cast at le
        apply max_le
        · nlinarith
        · linarith
      have P := mul_le_mul_of_nonneg_left
        (power (d:=d) (sub_nonneg.mpr lb) (sub_le_sub bc.le le_rfl)) kp
      have T := mul_le_mul_of_nonneg_right (sec _ _ _ (by linarith) ab bc cj)
        (by positivity : (0:ℝ) ≤ d+1)
      linarith only [ih _ lb (bc.le.trans cj) bn, P,T]
  rw [div_le_iff₀ (by positivity)]
  have lift : Continuous (fun h : ℝ => K * (j-2*h)^(d+1)) := by fun_prop
  have k : K * (j-2*0)^(d+1) ≤ f j * (d+1 : ℝ) := by
    refine le_of_tendsto (lift.continuousWithinAt (x:=0) (s:=Set.Ioi 0)) ?_
    filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < j/2)] with h hp
    obtain ⟨n,hn⟩ := exists_nat_gt (j/h)
    have hj := (div_lt_iff₀ hp.1).mp hn
    exact go _ hp.1 n j (by linarith [hp.2]) le_rfl (by linarith [hp.1])
  simpa using k


lemma clip_stairs {A : Type*} [Lattice A] [Ranked A] [Lowers A] [OrderBot A]
    {u : ℝ} {x : A} (jp : 0 < j) (up : 0 < u) (kp : 0 ≤ K) (bot : rk (⊥ : A) = 0)
    (sec : ∀ a b c : ℝ, 0 < a → a < b → b < c → c ≤ j →
      ∀ ε : ℝ, 0 < ε → (1-ε) * (u*(c-b)) * (K*a^d) ≤
        clip (lower (u*(j-c)) x) ⊥ (u*(c-b))) :
    (u*K) * j^(d+1) / (d+1 : ℝ) ≤ rk x := by
  suffices (u*K) * j^(d+1) / (d+1 : ℝ) ≤ gap (lower (u*(j-j)) x) ⊥ from
    by simpa [gap_eq,bot] using this
  refine stairs jp (mul_nonneg up.le kp) (fun c => gap (lower (u*(j-c)) x) ⊥)
    (fun _ => gap_nonneg ..) (fun a b c ha ab bc cj => ?_)
  rw [show (c-b)*(u*K*a^d) = (1-0)*(u*(c-b))*(K*a^d) by ring]
  have lim : Continuous (fun ε : ℝ => (1-ε)*(u*(c-b))*(K*a^d)) := by fun_prop
  refine le_of_tendsto (lim.continuousWithinAt (s:=Set.Ioi 0) (x:=0)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε ep
  refine (sec a b c ha ab bc cj ε ep).trans_eq ?_
  rw [clip, ← lower_add (by positivity) (mul_nonneg up.le (sub_nonneg.mpr cj)),
    show u*(c-b)+u*(j-c)=u*(j-b) by ring]

end OAI.NumberTheory.Langlands.LatticeModifications.Sconce
