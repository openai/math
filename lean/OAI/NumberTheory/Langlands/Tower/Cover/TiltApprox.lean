module

public import OAI.NumberTheory.Langlands.Tower.TiltOps
public import OAI.NumberTheory.Langlands.Tower.Cover.LiftRoots
public import OAI.NumberTheory.Langlands.Param.Approx

/-!
# Approximate roots over the analytic tilt

Lifting roots in the dense cover and sharpening by Frobenius.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Tower.Cover

open IsUltrametricDist Finset

variable {p : ℕ} [Fact p.Prime] {S : Set (Cp p)} {T : Tower (Cp p) S}

local notation "F" => Tilt p (Cp p)
local notation "e" => (p : ℝ)⁻¹

private theorem small : e < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

structure Pair (x : F) (y : Cp p) : Prop where
  bound : ‖x‖ ≤ 1
  near : ‖x.sharp - y‖ ≤ e

variable {x x' : Tilt p (Cp p)} {y y' : Cp p}

theorem Pair.right (h : Pair x y) : ‖y‖ ≤ 1 := by
  rw [← sub_sub_cancel x.sharp y, sub_eq_add_neg]
  apply (norm_add_le_max ..).trans
  rw [Tilt.norm_sharp, norm_neg]
  exact max_le h.bound (h.near.trans small.le)

theorem Pair.add (h : Pair x y) (h' : Pair x' y') : Pair (x+x') (y+y') := by
  refine ⟨(norm_add_le_max ..).trans (max_le h.bound h'.bound), ?_⟩
  rw [← sub_add_sub_cancel _ (x.sharp + x'.sharp)]
  apply (norm_add_le_max ..).trans
  refine max_le ((Tilt.norm_sharp_add_sub_le ..).trans
    (mul_le_of_le_one_right (by positivity) (max_le h.bound h'.bound))) ?_
  rw [add_sub_add_comm]
  exact (norm_add_le_max ..).trans (max_le h.near h'.near)

theorem Pair.mul (h : Pair x y) (h' : Pair x' y') : Pair (x*x') (y*y') := by
  refine ⟨by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) h.bound).trans h'.bound, ?_⟩
  rw [map_mul, ← sub_add_sub_cancel _ (y * x'.sharp), ← sub_mul, ← mul_sub]
  apply (norm_add_le_max ..).trans
  rw [norm_mul, norm_mul, Tilt.norm_sharp]
  exact max_le ((mul_le_of_le_one_right (norm_nonneg _) h'.bound).trans h.near)
    ((mul_le_of_le_one_left (norm_nonneg _) h.right).trans h'.near)

theorem Pair_sharp (hx : ‖x‖ ≤ 1) : Pair x x.sharp :=
  ⟨hx, by simp⟩

theorem Pair.pow (h : Pair x y) (k : ℕ) : Pair (x^k) (y^k) := by
  induction k with
  | zero => simpa using Pair_sharp (x := (1 : F)) (by simp)
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem Pair_sum (a : ℕ → F) (b : ℕ → Cp p) (n : ℕ) (h : ∀ i < n, Pair (a i) (b i)) :
    Pair (∑ i ∈ range n, a i) (∑ i ∈ range n, b i) := by
  induction n with
  | zero => simpa using Pair_sharp (x := (0 : F)) (by simp)
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    exact (ih (fun _ hi => h _ (Nat.lt_succ_of_lt hi))).add (h _ (Nat.lt_succ_self n))

theorem root_mod (a : ℕ → F) (b : ℕ → Cp p) (n : ℕ) (h : ∀ i < n, Pair (a i) (b i))
    (x : F) (hx : x.sharp ^ n + ∑ i ∈ range n, b i * x.sharp ^ i = 0) :
    ‖x‖ ≤ 1 ∧ ‖x ^ n + ∑ i ∈ range n, a i * x ^ i‖ ≤ e := by
  have hb : ‖x‖ ≤ 1 := by
    by_contra! hh
    have hn : ‖∑ i ∈ range n, b i * x.sharp ^ i‖ < ‖x‖ ^ n := by
      refine sum_induction _ (fun y => ‖y‖ < ‖x‖ ^ n)
        (fun _ _ hy hz => (norm_add_le_max ..).trans_lt (max_lt hy hz)) ?_ ?_
      · rw [norm_zero]; exact pow_pos (zero_lt_one.trans hh) _
      · intro i hi
        rw [norm_mul, norm_pow, Tilt.norm_sharp]
        exact (mul_le_of_le_one_left (by positivity) (h _ (mem_range.mp hi)).right).trans_lt
          (pow_lt_pow_right₀ hh (mem_range.mp hi))
    rw [eq_neg_of_add_eq_zero_right hx, norm_neg, norm_pow, Tilt.norm_sharp] at hn
    exact lt_irrefl _ hn
  have hs : Pair (∑ i ∈ range n, a i * x ^ i) (∑ i ∈ range n, b i * x.sharp ^ i) :=
    Pair_sum _ _ _ (fun i hi => (h i hi).mul ((Pair_sharp hb).pow i))
  exact ⟨hb, by simpa only [hx, sub_zero, Tilt.norm_sharp] using
    (((Pair_sharp hb).pow n).add hs).near⟩

theorem coarse (L : T.Cover) (n : ℕ) (hn : 0 < n) (a : ℕ → T.X → F)
    (ha : ∀ i < n, T.TiltFn (a i)) (hh : ∀ i < n, ∀ t, ‖a i t‖ ≤ 1) :
    ∃ u, T.TiltFn u ∧ ∀ t, ‖u t‖ ≤ 1 ∧ ‖u t ^ n + ∑ i ∈ range n, a i t * u t ^ i‖ ≤ e := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  choose! b hb using fun i hi => L.dense (ha i hi).sharp e (inv_pos.mpr hp)
  obtain ⟨y, hy⟩ := L.solve hn b
  obtain ⟨u, hu, hue, _⟩ := L.lift y
  refine ⟨u, hu, fun t => root_mod _ (fun i => L.eval t (b i)) n
    (fun i hi => ⟨hh i hi t, hb i hi t⟩) (u t) ?_⟩
  simpa [hue] using congrArg (L.eval t) hy

public theorem approx (L : T.Cover) : Param.Approx T.tiltAlgebra := by
  intro n hn a ha hh ε he
  have hp := (Fact.out : p.Prime).one_lt
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one he (small (p := p))
  let r := AG.pfrobEquiv F p ^ k
  let b i t := r.symm (a i t)
  have hr (i t) : r (b i t) = a i t := r.apply_symm_apply _
  have hr' (i) : (fun t => b i t ^ p ^ k) = a i := funext fun t =>
    (Witt.pfrobEquiv_pow_apply ..).symm.trans (hr i t)
  have hb i (hi : i < n) : T.TiltFn (b i) := by
    apply TiltFn.of_pow k
    rw [hr']
    exact ha i hi
  have hb' i (hi : i < n) t : ‖b i t‖ ≤ 1 := by
    by_contra! h
    apply not_lt_of_ge (hh i hi t)
    rw [← hr']
    simpa only [norm_pow] using one_lt_pow₀ h (pow_pos (Nat.zero_lt_of_lt hp) k).ne'
  obtain ⟨u, hu, hus⟩ := L.coarse n hn b hb hb'
  refine ⟨fun t => u t ^ p ^ k, hu.pow _, fun t => ?_, fun t => ?_⟩
  · rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hus t).1
  · let z := u t ^ n + ∑ i ∈ range n, b i t * u t ^ i
    have rz : r z = (u t ^ p ^ k)^n + ∑ i ∈ range n, a i t * (u t ^ p ^ k)^i := by
      simp only [z, map_add, map_pow, map_sum, map_mul, hr, ← Witt.pfrobEquiv_pow_apply]
      rfl
    rw [← rz, Witt.pfrobEquiv_pow_apply, norm_pow]
    refine (pow_le_pow_left₀ (norm_nonneg _) (hus t).2 _).trans (le_trans ?_ hk.le)
    exact pow_le_pow_of_le_one (by positivity) small.le (Nat.lt_pow_self hp).le

end OAI.NumberTheory.Langlands.Tower.Cover
