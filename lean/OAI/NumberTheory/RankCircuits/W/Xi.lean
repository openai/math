module

public import OAI.NumberTheory.RankCircuits.W.Depth

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.W

open Filter Topology Real

variable {p : Nat.Primes} {A : Type*} [NormedCommRing A] [WBase A]
  [NormedAlgebra (Cp p) A]

-- For scalar facts not involving A
local notation "pW" => (p.val : W p A)
local notation "q" => (p.val : ℝ)


lemma head_congr {x y : W p A} (h : pW ∣ x-y) : head x = head y :=
  head_eq (head_teich y) ((sub_add_sub_cancel x y (head y)) ▸ dvd_add h (head_dvd y))

lemma head_scalar (t : Ainf p) : head (scalar A t) = scalar A (head t) :=
  head_eq (head_teich t).scalar (by simpa using map_dvd (scalar A) (head_dvd t))

lemma ghost_head_unit (t : Ainf p) (i) :
    ‖ghost i t‖ = 1 ↔ ‖ghost i (head t)‖ = 1 := by
  have d := lt_of_le_of_lt (ghost_head_le t i) (inv_lt_one_of_one_lt₀ (q_gt p))
  constructor
  · intro h
    by_contra! h'
    have := IsUltrametricDist.norm_add_le_max (ghost i t - ghost i (head t)) (ghost i (head t))
    rw [sub_add_cancel, h] at this
    exact lt_irrefl _ (this.trans_lt (max_lt d ((norm_ghost_le ..).lt_of_ne h')))
  · intro h
    by_contra! h'
    rw [norm_sub_rev] at d
    have := IsUltrametricDist.norm_add_le_max (ghost i (head t) - ghost i t) (ghost i t)
    rw [sub_add_cancel, h] at this
    exact lt_irrefl _ (this.trans_lt (max_lt d ((norm_ghost_le ..).lt_of_ne h')))


private lemma unit_ghost_zero (t : Ainf p) (h : ‖ghost 0 t‖ = 1) : IsUnit t := by
  rw [ghost_head_unit] at h
  obtain ⟨y,_,e⟩ := teich_div (head_teich t) (x := (1 : Ainf p)) .one (by simp [h])
  rw [scalar_self] at e
  have u : IsUnit (t*y) := by
    have h' : t*y = 1 + (t-head t)*y := by rw [e]; ring
    rw [h']
    exact unit_one_add (dvd_mul_of_dvd_left (head_dvd _) _)
  exact isUnit_of_mul_isUnit_left u

lemma unit_ghost (t : Ainf p) (i) : IsUnit t ↔ ‖ghost i t‖ = 1 := by
  constructor
  · intro h
    obtain ⟨y,e⟩ := isUnit_iff_exists_inv.mp h
    refine le_antisymm (norm_ghost_le _ _) ?_
    calc
      _ = ‖ghost i t‖ * ‖ghost i y‖ := by rw [← norm_mul, ← map_mul,e,map_one,norm_one]
      _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) (norm_ghost_le ..)
  · intro h
    simpa using (unit_ghost_zero (phi i t) (by simpa)).map (phi i).symm


lemma scalar_cancel_p (t : Ainf p) (ht : head t ≠ 0) (x : W p A)
    (n : ℕ) (h : pW^n ∣ scalar A t * x) : pW^n ∣ x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hx := head_eq_zero.mpr ((dvd_pow_self _ n.succ_ne_zero).trans h)
    rw [head_mul, head_scalar] at hx
    have hxg := congrArg (ghost 0) hx
    rw [map_mul, ghost_scalar, map_zero] at hxg
    have hu : IsUnit (ghost 0 (head t)) :=
      isUnit_iff_ne_zero.mpr (fun h => ht ((head_teich _).eq_zero_of_ghost 0 h))
    obtain ⟨y,rfl⟩ := head_eq_zero.mp ((head_teich x).eq_zero_of_ghost 0
      ((hu.map (algebraMap _ A)).mul_right_inj.mp (by rw [hxg,mul_zero])))
    obtain ⟨z,e⟩ := h
    rw [mul_left_comm, pow_succ', mul_assoc] at e
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih y ⟨z,regular.left e⟩)

lemma scalar_regular_head (t : Ainf p) (ht : head t ≠ 0) : IsRegular (scalar A t) := by
  rw [Commute.isRegular_iff (Commute.all _)]
  intro x y h
  apply sub_eq_zero.mp
  beta_reduce at h
  exact separated _ fun n => scalar_cancel_p t ht _ _ (by simp [mul_sub,h])


private lemma peel (t : Ainf p) (ht : ghost 0 t = 0)
    (hne : q⁻¹ ≤ ‖ghost 0 (head t)‖)
    (x : W p A) (hx : ghost 0 x = 0) :
    ∃ y z, ghost 0 z = 0 ∧ x = scalar A t * y + pW*z := by
  have h : ‖ghost 0 (head x)‖ ≤ q⁻¹ := by simpa [hx] using ghost_head_le x 0
  obtain ⟨y,_,he⟩ := teich_div (head_teich t) (head_teich x) (h.trans hne)
  have d : pW ∣ scalar A (head t) - scalar A t := by
    rw [← map_sub, ← map_natCast (scalar A)]
    exact map_dvd _ (dvd_sub_comm.mpr (head_dvd _))
  obtain ⟨z,hz⟩ : pW ∣ x - scalar A t * y := by
    rw [← sub_add_sub_cancel _ (head x)]
    apply dvd_add (head_dvd _)
    rw [he, ← sub_mul]
    exact dvd_mul_of_dvd_left d _
  refine ⟨y,z,?_,sub_eq_iff_eq_add'.mp hz⟩
  apply (p_unit_alg p A).mul_right_inj.mp
  simpa [hx,ht] using congrArg (ghost 0) hz.symm


lemma generator_zero (t : Ainf p) (ht : ghost 0 t = 0)
    (hne : q⁻¹ ≤ ‖ghost 0 (head t)‖)
    (x : W p A) :
    scalar A t ∣ x ↔ ghost 0 x = 0 := by
  constructor
  · rintro ⟨y,rfl⟩; simp [ht]
  intro hx
  have hn : head t ≠ 0 := by
    intro e
    simp [e] at hne
    exact p.prop.ne_zero hne
  have approx (n : ℕ) : ∃ y, pW^n ∣ x - scalar A t * y := by
    induction n generalizing x with
    | zero => exact ⟨0,by simp⟩
    | succ n ih =>
      obtain ⟨y,z,hz,rfl⟩ := peel t ht hne x hx
      obtain ⟨w,a,ha⟩ := ih z hz
      exact ⟨y+pW*w,a, by rw [pow_succ]; linear_combination pW*ha⟩
  choose f hf using approx
  obtain ⟨y,hy⟩ := complete f (by
    intro n
    apply scalar_cancel_p t hn
    rw [mul_sub]
    simpa using dvd_sub (hf n) ((pow_dvd_pow pW n.le_succ).trans (hf (n+1))))
  refine ⟨y, sub_eq_zero.mp (separated _ fun n => ?_)⟩
  rw [← sub_add_sub_cancel _ (scalar A t * f n)]
  refine dvd_add (hf n) ?_
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (dvd_sub_comm.mpr (hy n)) _


lemma generator (j : ℤ) (t : Ainf p) (ht : ghost j t = 0)
    (hne : q⁻¹ ≤ ‖ghost j (head t)‖)
    (x : W p A) :
    scalar A t ∣ x ↔ ghost j x = 0 := by
  have h := generator_zero (phi j t) (by simpa) (by simpa) (phi j x)
  rw [← phi_scalar, ghost_phi, zero_add] at h
  rw [← h]
  exact ⟨map_dvd _, fun h' => by simpa using map_dvd (phi j).symm h'⟩

lemma xi_ghost_zero (p : Nat.Primes) : ghost 0 (xi p) = 0 := by
  simp [xi, (pflat_spec p).2]

lemma head_neg_xi (p : Nat.Primes) : head (-xi p) = pflat p :=
  head_eq (pflat_spec p).1 (by simp [xi])

lemma xi_regular : IsRegular (scalar A (xi p)) := by
  apply scalar_regular_head
  intro h
  have : pflat p = 0 := by rwa [← head_neg_xi, head_eq_zero, dvd_neg, ← head_eq_zero]
  have h' := (pflat_spec p).2
  rw [this, map_zero] at h'
  exact (p_unit p).ne_zero h'.symm

lemma xi_dvd (x : W p A) : scalar A (xi p) ∣ x ↔ ghost 0 x = 0 := by
  rw [← neg_dvd, ← map_neg]
  exact generator_zero _ (by simp [xi_ghost_zero])
    (by rw [head_neg_xi, (pflat_spec p).2, cp_norm_p]) x


lemma xi_ghost_ne {j : ℤ} (hj : j ≠ 0) : ghost j (xi p) ≠ 0 := by
  obtain ⟨ht,h⟩ := pflat_spec p
  have hh : ‖ghost 0 (pflat p)‖ = exp (-log q) := by
    rw [h, cp_norm_p, exp_neg, exp_log (q_pos p)]
  intro he
  rw [xi, map_sub, map_natCast, sub_eq_zero] at he
  have hhj := ht.ghost_norm hh j
  rw [h, he, hhj, exp_eq_exp, neg_inj] at hh
  have e : q^j = q^(0:ℤ) :=
    mul_right_cancel₀ (log_pos p).ne' (by simpa)
  exact hj ((zpow_right_strictMono₀ (q_gt p)).injective e)

end OAI.NumberTheory.RankCircuits.W
