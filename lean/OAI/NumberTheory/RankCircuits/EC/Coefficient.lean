module
import Mathlib.RingTheory.RootsOfUnity.Complex
public import OAI.NumberTheory.RankCircuits.EC.DiskMax
public import OAI.NumberTheory.RankCircuits.EC.Weierstrass

/-!
# Absolute-value estimates for Weierstrass coefficients

Exponential cost in degree, exact at standard places.
Even/odd split reduces to univariate polynomials.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

namespace World

lemma exists_count (w : World) (m : ℕ) : ∃ n : ℕ, m < n ∧ w.v (n:ℂ) = w.loss n := by
  cases w with
  | inf => exact ⟨_,m.lt_succ_self,by mist only⟩
  | @fin p e =>
    obtain ⟨q,l,qpr⟩ := Nat.exists_infinite_primes (max (m+1) (p.val+1))
    exact ⟨q,by omega,(v_nat_unit ..).mpr
      (mt (Nat.prime_dvd_prime_iff_eq p.prop qpr).mp (by omega))⟩

lemma cauchy (w : World) {ι : Type*} (s : Finset ι) (p : ι → ℕ) (c : ι → ℂ)
    (inj : Set.InjOn p s) (x : ℂ) {A : ℝ}
    (h : ∀ z, w.v z = w.v x → w.v (∑ i ∈ s, c i * z^p i) ≤ A)
    {i} (hi : i ∈ s) :
    w.v (c i * x^p i) ≤ A := by
  obtain ⟨n,l,r⟩ := w.exists_count (s.sup p)
  have pos : 0 < n := by omega
  have sm {j} (hj : j ∈ s) : p j < n := lt_of_le_of_lt (Finset.le_sup (f := p) hj) l
  obtain ⟨ζ,hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ n := ⟨_,Complex.isPrimitiveRoot_exp _ pos.ne'⟩
  have vζ := w.v_of_pow pos hζ.pow_eq_one

  let F (k : ℕ) := ∑ j ∈ s, c j * x ^ p j * (ζ ^ p j / ζ ^ p i) ^ k
  have sum : ∑ k ∈ Finset.range n, F k = c i * x ^ p i * n := by
    have nz : ζ ^ p i ≠ 0 := pow_ne_zero _ (by mist +canonProp only [vζ])
    unfold F
    rw [Finset.sum_comm]
    simp_rw [←Finset.mul_sum]
    rw [Finset.sum_eq_single_of_mem i hi]
    · simp [div_self nz]
    · intro j hj ne
      have u : ζ ^ p j / ζ ^ p i ≠ 1 := mt (div_eq_one_iff_eq nz).mp
        (mt (hζ.pow_inj (sm hj) (sm hi)) (mt (inj hj hi) ne))
      rw [geom_sum_eq u, div_pow, pow_right_comm ζ _ n,pow_right_comm ζ (p i) n,
        hζ.pow_eq_one]
      simp
  have b (k : ℕ) : w.v (F k) ≤ A := by
    have a : F k = (∑ j ∈ s, c j * (x*ζ^k)^p j) / (ζ ^ p i)^k := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun j _ ↦ by rw [div_pow,mul_pow,pow_right_comm ζ k]; ring)
    rw [a,map_div₀,map_pow,map_pow,vζ,one_pow,one_pow,div_one]
    exact h _ (by simp [vζ])
  have ub := w.v_sum (Finset.range n) F ((w.v.nonneg _).trans (b 0)) (fun k _ ↦ b k)
  rw [sum,map_mul,r,Finset.card_range,mul_comm] at ub
  exact le_of_mul_le_mul_left ub (by mist only [pos])

end World

namespace Geo

variable (E : Geo) (w : World) {d : ℕ}

lemma v_two : 1 ≤ w.v 2 * E.slack w := by
  cases w with
  | inf => mist only
  | @fin p e =>
    by_cases ne : p.val ≠ 2
    · have h : (World.fin e).v 2 = 1 := by
        exact_mod_cast (World.v_nat_unit e 2).mpr
          (mt (Nat.prime_dvd_prime_iff_eq p.prop Nat.prime_two).mp ne)
      mist only [h]
    · have np := not_not.mp ne
      have bad : ¬ E.Good p := fun h ↦ by have := h.1; omega
      have v : (World.fin e).v 2 = (2:ℝ)⁻¹ := by simpa [np] using World.v_p e
      rw [E.slack_fin, ite_eq_right bad]
      mist only [v]

section

attribute [local mist_rule] World.v_sub

lemma y_big {P} (h : E.slack w ^ 4 < w.v (E.T.x P)) : 1 ≤ w.v (E.T.y P) := by
  have np : P ≠ 0 := by rintro rfl; rw [Theta.x_zero] at h; mist only [h]
  have e : E.T.x P ^ 3 = E.T.y P ^ 2 - E.b - E.a * E.T.x P := by
    rw [show _ = _ from E.on np]; ring
  mist only [h,congrArg w.v e,E.v_coeff w]

end

variable (c : Weight d → ℂ)

def probeSum (P) := ∑ i, c i * E.T.mono i P

def partSet (d k : ℕ) : Finset (Weight d) :=
  Finset.univ.filter (fun i ↦ ypow i = k)

def part (k : ℕ) (x : ℂ) := ∑ i ∈ partSet d k, c i * x ^ xpow i

lemma probe_decomp (P) :
    E.probeSum c P = part c 0 (E.T.x P) + part c 1 (E.T.x P) * E.T.y P := by
  unfold probeSum part
  rw [Finset.sum_mul]
  simp only [partSet, Finset.sum_filter,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h : ypow i = 0 ∨ ypow i = 1 := by unfold ypow; omega
  rcases h with h|h <;> simp [Theta.mono,h,mul_assoc]

lemma part_bound (x : ℂ) (hx : E.slack w ^ 4 < w.v x) {A : ℝ}
    (h : ∀ P, E.T.x P = x → w.v (E.probeSum c P) ≤ A) (k : ℕ) (hk : k ≤ 1) :
    w.v (part c k x) ≤ E.slack w ^ 2 * A := by
  obtain ⟨P,_,rfl⟩ := E.T.x_surj x
  have a := E.probe_decomp c P
  have b := E.probe_decomp c (-P)
  rw [Theta.x_neg,Theta.y_neg] at b
  have p := h P rfl; have q := h (-P) (by simp)
  interval_cases k
  · have e : 2 * part c 0 (E.T.x P) = E.probeSum c P + E.probeSum c (-P) := by rw [a,b]; ring
    mist only [p,q,congrArg w.v e,w.v_add (E.probeSum c P) (E.probeSum c (-P)),E.v_two w]
  · have e : 2 * part c 1 (E.T.x P) * E.T.y P = E.probeSum c P - E.probeSum c (-P) := by
      rw [a,b]; ring

    mist only [p,q,congrArg w.v e,w.v_sub (E.probeSum c P) (E.probeSum c (-P)),
      E.v_two w,E.y_big w hx]

open Filter Topology

lemma cauchy_delta {A : ℝ}
    (h : ∀ P, P ≠ 0 → w.v (E.probeSum c P) * (E.delta w P)^d ≤ A)
    (i : Weight d) : w.v (c i) ≤ E.slack w ^ 2 * (A * (E.slack w ^ 4)^d) := by
  let S := E.slack w ^ 4
  have sp : 0 < S := by mist only
  apply ge_of_tendsto ((continuous_const.mul
    (continuous_const.mul (continuous_id'.pow d))).continuousWithinAt (s := Set.Ioi S))
  filter_upwards [self_mem_nhdsWithin] with R hr
  change S < R at hr
  change _ ≤ E.slack w ^ 2 * (A * R^d)
  obtain ⟨x,l,u⟩ := w.exists_between sp hr
  have bound P (hp : w.v (E.T.x P) = w.v x) : w.v (E.probeSum c P) ≤ A * R ^ d := by
    have ne : P ≠ 0 := by rintro rfl; rw [Theta.x_zero] at hp; mist only [l,hp]
    have low : 1 ≤ E.delta w P * R := by mist only [hp,l,u,E.delta_x w ne]
    calc
      _ ≤ w.v (E.probeSum c P) * (E.delta w P * R)^d :=
        le_mul_of_one_le_right (w.v.nonneg _) (one_le_pow₀ low)
      _ ≤ _ := by
        rw [mul_pow,←mul_assoc]
        exact mul_le_mul_of_nonneg_right (h P ne) (pow_nonneg (sp.trans hr).le _)

  calc
    _ ≤ w.v (c i * x ^ xpow i) := by
      rw [map_mul,map_pow]
      exact le_mul_of_one_le_right (w.v.nonneg _) (one_le_pow₀ (by mist only [l]))
    _ ≤ _ := by
      refine w.cauchy (partSet d (ypow i)) (fun j ↦ xpow j) c ?_ x ?_ (by simp [partSet])
      · intro j hj k hk eq
        change xpow j = xpow k at eq
        simp only [Finset.mem_coe, partSet, Finset.mem_filter] at hj hk
        exact Subtype.ext (by
          rw [← weight_eq (mem_weights.mp j.property).2,←weight_eq (mem_weights.mp k.property).2,
            hj.2,hk.2,eq])
      · intro y hy
        exact E.part_bound w c y (hy.symm ▸ l)
          (fun P h ↦ bound P (by rw [h,hy])) _ (by unfold ypow; omega)

lemma coeff_bound {A : ℝ}
    (h : ∀ x, w.v (∑ i, c i * E.T.mon d i x) / E.weight w d 0 x ≤ A) (i : Weight d) :
    w.v (c i) ≤ E.slack w ^ (4*d+2) * A := by
  rw [pow_add,pow_mul,show _ * E.slack w ^ 2 * A = E.slack w ^ 2 * (A*(E.slack w ^ 4)^d) by ring]
  apply E.cauchy_delta w
  intro P hp
  obtain ⟨x,rfl⟩ := pr_surjective P
  have a := h x
  rw [E.T.sum_mon_of_ne c hp,map_mul,map_pow,metric,mul_pow,
    weight_zero,Int.cast_natCast,Real.exp_nat_mul] at a
  rw [mul_right_comm, mul_div_cancel_right₀ _ (by positivity)] at a
  rwa [mul_comm]

lemma mon_bound {i} (hi : i ∈ weights d) (x) :
    w.v (E.T.mon d i x) ≤ E.slack w ^ (2*d) * E.weight w d 0 x := by
  let B := E.slack w ^ 2 * Real.exp (E.logN w (pr x))
  have a : w.v (E.T.sigma x) ≤ B := by mist only [E.metric w x]
  have b : w.v (E.T.X x) ≤ B^2 := by
    have h := E.X_bounds w x
    dsimp only at h
    mist only [h]
  have c : w.v (E.T.Y x) ≤ B^3 := by mist only [E.Y_bound w x]
  rw [weight_zero,Int.cast_natCast,Real.exp_nat_mul,pow_mul,←mul_pow,
    Theta.mon,map_mul,map_mul,map_pow,map_pow,map_pow]
  change _ ≤ B^d
  have hB : 0 ≤ B := by mist only
  calc
    _ ≤ B^(d-i) * (B^2)^xpow i * (B^3)^ypow i := by
      exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (w.v.nonneg _) a _)
        (pow_le_pow_left₀ (w.v.nonneg _) b _) (pow_nonneg (w.v.nonneg _) _) (pow_nonneg hB _))
        (pow_le_pow_left₀ (w.v.nonneg _) c _) (pow_nonneg (w.v.nonneg _) _) (by positivity)
    _ = B^d := by
      rw [mul_assoc,←pow_mul,←pow_mul,←pow_add,weight_eq (mem_weights.mp hi).2,
        ←pow_add,Nat.sub_add_cancel (mem_weights.mp hi).1]

end Geo
end OAI.NumberTheory.RankCircuits.EC
