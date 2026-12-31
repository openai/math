module

public import OAI.NumberTheory.Langlands.Price.Highland.Snow

/-!
# Charge expansion and rigidity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price.Highland

open Complex (I)
open Filter Topology Set

lemma ray_angle {v : ℂ} (h : v ∈ uhp) (d : ℕ) :
    ray (angle d v) = (‖v‖ / (-v))^d := by
  have n := nz h
  rw [ray, show ((Real.pi * angle d v : ℝ) : ℂ) * I =
    (d : ℂ) * (Real.pi*I - v.arg*I) by
      unfold angle
      push_cast
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp,
    Complex.exp_nat_mul,Complex.exp_sub,Complex.exp_pi_mul_I]
  congr 1
  apply (div_eq_div_iff (Complex.exp_ne_zero _) (neg_ne_zero.mpr n)).mpr
  simp [Complex.norm_mul_exp_arg_mul_I]

lemma at_zoom {C : TriCat.{0}} (P : ℂ → Price C)
    {v : ℂ} (h : v ∈ uhp) (d : ℕ) {δ : ℝ} (s : 0 < δ) (X : C) :
    (zoom P d δ v).Z X =
      (((δ : ℂ)^d)⁻¹ * (P (δ*v)).Z X) / (-v)^d := by
  have := normpos h
  rw [zoom, scale_Z _ (by positivity), ← angle, ray_angle h d]
  push_cast
  rw [mul_pow,div_pow]
  have : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast this.ne'
  field_simp


open DG CategoryTheory

variable {C : DGCat.{0}} [Stable C] {ι : Type} {U : UFrame ι}
  {K : BUP U (fun _ => C)} {p : Zoom K}

lemma delta_eval (h : p.Valid) (i : ι) (X : C.Obj) (v : ℂ) :
    ((p.δ i : ℂ)^p.d)⁻¹ * (p.F X).eval (p.δ i * v) =
      ∑ k ∈ Finset.range (p.D+1), tight (p.δ i) p.d (p.F X) k * v^k := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (h.drop.poly.deg X)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [mul_pow, tight]
  ring

namespace Trail

variable {x : ι → C.Obj} {X : K.cat.Obj} (h : Trail p x X)
include h

lemma delta_limit (v : ℂ) :
    Tendsto (fun i => ((p.δ i : ℂ)^p.d)⁻¹ * (p.F (x i)).eval (p.δ i * v)) U.f
      (𝓝 (∑ k ∈ Finset.range (p.D+1), scaled p x k * v^k)) := by
  simp_rw [delta_eval h.toValid]
  exact tendsto_finsetSum _ fun _ _ => (h.scaled_limit _).mul_const _

theorem charge_sum {v} (a : v ∈ uhp) :
    (p.price v).Z X = (∑ k ∈ Finset.range (p.D+1), scaled p x k * v^k) / (-v)^p.d := by
  refine tendsto_nhds_unique (h.charges a) (((h.delta_limit v).div_const _).congr' ?_)
  filter_upwards [pos h.toValid] with i s
  rw [h.drop.poly.eval (scale_in s a),Zoom.comp,at_zoom _ a _ s]

lemma single (r : p.Rigid X) (v : ℂ) :
    (∑ k ∈ Finset.range (p.D+1), scaled p x k * v^k) = fixed p x p.d * v^p.d := by
  rw [Finset.sum_eq_single_of_mem p.d (Finset.mem_range.mpr (Nat.lt_succ_of_le h.drop.d_le))
    (fun k _ ne => by rw [h.scaled_only r ne,zero_mul]),h.center]

theorem rigid_charge (r : p.Rigid X) {v} (a : v ∈ uhp) :
    (p.price v).Z X = (-1)^p.d * fixed p x p.d := by
  rw [h.charge_sum a,h.single r,div_eq_iff (pow_ne_zero _ (neg_ne_zero.mpr (nz a))),
    mul_right_comm,← mul_pow]
  simp [mul_comm]

lemma rigid_sign (r : p.Rigid X) :
    fixed p x p.d = (-1)^p.d * (p.price I).Z X := by
  rw [h.rigid_charge r north, ← mul_assoc, ← mul_pow]
  simp

lemma tiny_limit (r : p.Rigid X) :
    Tendsto (fun i => ((p.δ i : ℂ)^p.d)⁻¹ * (p.F (x i)).eval (-p.δ i : ℂ)) U.f
      (𝓝 ((p.price I).Z X)) := by
  have t := h.delta_limit (-1)
  rw [h.single r,mul_comm] at t
  rw [h.rigid_charge r north]
  simpa using t

lemma fixed_eval (z : ℂ) :
    Tendsto (fun i => (p.F (x i)).eval z) U.f
      (𝓝 (∑ k ∈ Finset.range (p.D+1), fixed p x k * z^k)) := by
  simp_rw [fun X => Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (h.drop.poly.deg X))]
  exact tendsto_finsetSum _ fun _ _ => (h.fixed_limit _).mul_const _

end Trail

def drift (D : ℕ) (A r : ℝ) : ℝ := ((D+1) * ((max r 1)^D * toll D A))

lemma drift_pos {D : ℕ} {A r : ℝ} : 0 < drift D A r := by
  have := toll_pos (D := D) (A := A)
  unfold drift
  positivity

private lemma power_bound {a Y r : ℝ} {D d k : ℕ} (ap : 0 < a) (yp : 0 < Y) (small : a/Y ≤ r)
    (kd : d < k) (kD : k ≤ D) :
    a^k / Y^k ≤ (max r 1)^D * (a/Y) * (a/Y)^d := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_lt kd
  rw [← div_pow,pow_succ,pow_add]
  calc
    _ = (a/Y)^m * (a/Y) * (a/Y)^d := by ring
    _ ≤ _ := by
      have b : (a/Y)^m ≤ (max r 1)^D :=
        (pow_le_pow_left₀ (by positivity) (small.trans (le_max_left ..)) _).trans
          (pow_le_pow_right₀ (le_max_right ..) (by omega))
      gcongr

theorem Trail.fixed_error {x : ι → C.Obj} {X} (h : Trail p x X)
    (q : p.Rigid X) {a r : ℝ} (ap : 0 < a) (small : a/p.Y ≤ r) :
    ‖(∑ k ∈ Finset.range (p.D+1), fixed p x k * (-(a : ℂ))^k)
        - a^p.d * (p.price I).Z X‖ ≤
      a^p.d * (drift p.D p.A r * (a/p.Y)) * (p.price I).mass X := by
  have y := h.drop.y_pos
  have m := (p.price I).mass_nonneg X
  have t := toll_pos (D := p.D) (A := p.A)
  let c := a^p.d * ((max r 1)^p.D * toll p.D p.A * (a/p.Y)) * (p.price I).mass X
  rw [h.rigid_charge q north,
    show (a : ℂ)^p.d * _ = fixed p x p.d * (-a)^p.d by rw [← mul_assoc,← mul_pow]; ring,
    ← Finset.sum_erase_eq_sub (a := p.d) (h := Finset.mem_range.mpr (Nat.lt_succ_of_le h.drop.d_le))]
  let s := (Finset.range (p.D+1)).erase p.d
  have size : (s.card : ℝ) ≤ p.D+1 := by
    exact_mod_cast (Finset.card_le_card (Finset.erase_subset ..)).trans_eq (Finset.card_range _)
  have nn : 0 ≤ c := by unfold c; positivity
  refine (norm_sum_le_of_le _ (fun k hk => ?_ : ∀ k ∈ s, _ ≤ c)).trans ?_
  · obtain ⟨ne,g⟩ := Finset.mem_erase.mp hk
    rcases ne.lt_or_gt with l | l
    · rw [h.fixed_low l, zero_mul,norm_zero]
      exact nn
    rw [norm_mul,norm_pow,norm_neg,Complex.norm_real,Real.norm_of_nonneg ap.le]
    calc
      _ = (p.Y^k * ‖fixed p x k‖) * (a^k / p.Y^k) := by field_simp
      _ ≤ _ := by
        refine (mul_le_mul (h.fixed_bound k) (power_bound ap y small l
          (Nat.le_of_lt_succ (Finset.mem_range.mp g))) (by positivity) (by positivity)).trans ?_
        unfold c
        apply le_of_eq
        rw [div_pow]; field_simp
  · simp only [Finset.sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right size nn).trans
    unfold c drift
    exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.Price.Highland
