module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Degree.Blocks
public import Mathlib.Analysis.Normed.Field.Ultra

/-!
# Small elements have no eigenvalue collisions even after powering
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Degree

open IsUltrametricDist
variable {k : Type} [NormedField k] [IsUltrametricDist k] {r : ℝ} {x y : k}

private theorem small_mul (hr : r ≤ 1) (hx : ‖x-1‖ ≤ r) (hy : ‖y-1‖ ≤ r) :
    ‖x*y-1‖ ≤ r := by
  have xn : ‖x‖ ≤ 1 := by
    simpa using (norm_add_le_max (x-1) 1).trans (max_le (hx.trans hr) (by simp))
  rw [show x*y-1 = x*(y-1) + (x-1) by ring]
  exact (norm_add_le_max ..).trans (max_le (by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) xn).trans hy) hx)

private theorem small_pow (hr : r ≤ 1) (hx : ‖x-1‖ ≤ r) (m : ℕ) :
    ‖x^m-1‖ ≤ r := by
  induction m with
  | zero => simpa using (norm_nonneg _).trans hx
  | succ m ih => rw [pow_succ]; exact small_mul hr ih hx

private theorem inj (hr : r ≤ 1) (hp : ∀ p : ℕ, p.Prime → r < ‖(p : k)‖)
    {m : ℕ} (hm : 0 < m) (hx : ‖x-1‖ ≤ r) (hy : ‖y-1‖ ≤ r)
    (e : x ^ m = y ^ m) : x = y := by
  induction m using Nat.recOnMul generalizing x y with
  | zero => omega
  | one => simpa using e
  | prime m pm =>
    by_contra n
    have z := geom_sum₂_mul x y m
    rw [e,sub_self] at z
    have z' := (mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr n)
    have s : ‖∑ i ∈ Finset.range m, (x^i * y^(m-1-i) - 1)‖ ≤ r :=
      norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans hx)
        (fun i _ => small_mul hr (small_pow hr hx _) (small_pow hr hy _))
    exact (hp m pm).not_ge (by simpa [Finset.sum_sub_distrib,z'] using s)
  | mul a b i j =>
    apply i (Nat.pos_of_mul_pos_right hm) hx hy
    apply j (Nat.pos_of_mul_pos_left hm) (small_pow hr hx _) (small_pow hr hy _)
    simpa only [pow_mul] using e

private theorem radius (k : Type) [NormedField k] [IsUltrametricDist k] [CharZero k] :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ p : ℕ, p.Prime → r < ‖(p : k)‖ := by
  by_cases h : ∀ p : ℕ, p.Prime → 1 ≤ ‖(p : k)‖
  · obtain ⟨r,hp,hr⟩ := exists_between (zero_lt_one' ℝ)
    exact ⟨r,hp,hr.le,fun p e => hr.trans_le (h p e)⟩
  push Not at h
  obtain ⟨p,pp,hp⟩ := h
  obtain ⟨r,rp,hr⟩ := exists_between (norm_pos_iff.mpr
    (Nat.cast_ne_zero (R := k) |>.mpr pp.ne_zero))
  refine ⟨r,rp,(hr.trans hp).le, fun q pq => ?_⟩
  by_cases n : p = q
  · subst q; exact hr
  apply (hr.trans hp).trans_le
  by_contra! hq
  obtain ⟨a,b,e⟩ := ((Nat.coprime_primes pp pq).mpr n).isCoprime
  have eq : (a : k) * p + (b : k) * q = 1 := by exact_mod_cast e
  have t (z : ℤ) (x : k) (h : ‖x‖ < 1) : ‖(z : k) * x‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_intCast_le_one k z)).trans_lt h
  have z := (norm_add_le_max ..).trans_lt (max_lt (t a _ hp) (t b _ hq))
  simp [eq] at z

open Module Filter Topology
variable {G J : Type} [Group G] {X : FRep k G}

private theorem near [Fintype J] (b : Basis J k X) (hr : 0 < r)
    (g : G) (hg : ∀ i j, ‖b.coord i (((X.ρ g) - 1) (b j))‖ ≤ r)
    (hx : x ∈ values X g) : ‖x-1‖ ≤ r := by
  obtain ⟨v,n,hv⟩ := mem_values.mp hx
  obtain ⟨i,hi⟩ := exists_coord b n
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => ‖b.coord i v‖)
    ⟨i,Finset.mem_univ _⟩
  apply le_of_mul_le_mul_right _ ((norm_pos_iff.mpr hi).trans_le (hj i (Finset.mem_univ i)))
  have eq : b.coord j ((X.ρ g - 1) v) = (x-1) * b.coord j v := by
    simp [hv, sub_mul]
  rw [← norm_mul, ← eq]
  conv_lhs => rw [← b.sum_repr v, map_sum, map_sum]
  apply norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hr.le (norm_nonneg _))
  intro l hl
  rw [map_smul,map_smul,smul_eq_mul,norm_mul,mul_comm]
  exact mul_le_mul (hg _ _) (hj l hl) (norm_nonneg _) hr.le

theorem eventually_stable [TopologicalSpace G] [CharZero k] (h : X.IsContinuous) :
    ∀ᶠ g in 𝓝 (1 : G), Stable X g := by
  obtain ⟨r,rp,hr,hp⟩ := radius k
  let b := Module.finBasis k X
  have t : ∀ᶠ g in 𝓝 (1 : G), ∀ i j, ‖b.coord i ((X.ρ g - 1) (b j))‖ ≤ r := by
    simp_rw [eventually_all, LinearMap.sub_apply, map_sub]
    intro i j
    exact (((h (b j) (b.coord i)).sub continuous_const).norm).continuousAt.eventually
      (ge_mem_nhds (by simpa))
  filter_upwards [t] with g hg
  intro m hm x hx y hy
  exact inj hr hp hm (near b rp g hg hx) (near b rp g hg hy)
