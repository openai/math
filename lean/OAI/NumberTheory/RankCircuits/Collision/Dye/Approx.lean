module

public import OAI.NumberTheory.RankCircuits.Collision.Dye.Newton
public import OAI.NumberTheory.RankCircuits.Collision.Dye.Bit
public import OAI.NumberTheory.RankCircuits.Square.RowHt

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Collision.Sign

open Square EC EC.Job.Radicand
open Classical
variable {E : Env} (J : Job E) (p : Nat.Primes)

def value (σ : J.Gal) : J.K := if bit J σ then -1 else 1

private theorem close {x : Cp p} {d : ℝ} (hp : 2 < p.val) (h : ‖1-x^2‖ ≤ d) :
    ‖1-x‖ ≤ d ∨ ‖1-(-x)‖ ≤ d := by
  rw [show 1-x^2 = (1-x)*(1-(-x)) by ring, norm_mul] at h
  have w := IsUltrametricDist.norm_add_le_max (1-x) (1-(-x))
  rw [show 1-x+(1-(-x)) = 2 by ring, two_unit p hp, le_max_iff] at w
  rcases w with w|w
  · exact .inr ((le_mul_of_one_le_left (by positivity) w).trans h)
  · exact .inl ((le_mul_of_one_le_right (by positivity) w).trans h)

private theorem integral : IsIntegral ℤ (root J) := by
  have h : IsIntegral ℤ ((root J)^2) := by rw [root_sq]; exact isIntegral_intCast _
  exact IsIntegral.of_pow (by decide) h


private theorem size : house (root J) ≤ |(E.rad:ℝ)| + 1 := by
  refine house_le.mpr ⟨by positivity, fun σ => ?_⟩
  apply le_trans _ (Real.add_one_le_exp _)
  have e : ‖σ (root J)‖^2 = |(E.rad : ℝ)| := by
    rw [← norm_pow, ← map_pow, root_sq, map_intCast, Complex.norm_intCast]
  nlinarith [sq_nonneg (‖σ (root J)‖-1)]

def Letter (e : ℕ) : Prop :=
  ∃ c : J.K, IsIntegral ℤ c ∧
    house c ≤ e * Real.log p.val + (|(E.rad:ℝ)| + 1) ∧
    ∃ f : FinEmb J.K p → Prop, ∀ (v : FinEmb J.K p) (σ : J.Gal),
      ‖v (σ (value J σ - if f v then -c else c))‖ ≤ ‖(p.val : Cp p)^e‖

private theorem letter (hp : 2 < p.val) (e : ℕ) {a : ℤ} (ha : 0 ≤ a)
    (hu : a < (p.val : ℤ)^e) (hd : (p.val : ℤ)^e ∣ a^2*E.rad-1) :
    Letter J p e := by
  let c : J.K := a * root J
  refine ⟨c, (isIntegral_intCast a).mul (integral J),
    (house_mul ..).trans (add_le_add ?_ (size J)), ?_⟩
  · have hp' : 1 ≤ (p.val:ℝ) := by exact_mod_cast p.prop.one_lt.le
    refine house_le.mpr ⟨mul_nonneg (by positivity) (Real.log_nonneg hp'), fun σ => ?_⟩
    rw [Real.exp_nat_mul, Real.exp_log (by linarith), map_intCast, Complex.norm_intCast,
      abs_of_nonneg (by exact_mod_cast ha)]
    exact_mod_cast hu.le

  · let d := ‖(p.val : Cp p)^e‖
    let f := fun v : FinEmb J.K p => ¬ ‖1-v c‖ ≤ d
    refine ⟨f, fun v σ => ?_⟩
    let : Decidable (f v) := Classical.propDecidable _
    have h : ‖1-v (if f v then -c else c)‖ ≤ d := by
      split
      · rw [map_neg]
        refine (close p hp ?_).resolve_left ‹f v›
        rw [norm_sub_rev, ← map_pow, show c^2 = ((a^2*E.rad : ℤ) : J.K) by
          unfold c; rw [mul_pow,root_sq]; push_cast; rfl, map_intCast,
          show ((a^2*E.rad : ℤ) : Cp p) - 1 = ((a^2*E.rad-1 : ℤ) : Cp p) by simp]
        obtain ⟨r, hr⟩ := hd
        rw [hr]
        push_cast
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _)
          ((cp_norm_int ..).le.trans (Padic.norm_int_le_one _))
      · exact not_not.mp ‹¬f v›
    have ec : σ c = if bit J σ then -c else c := by
      unfold c
      rw [map_mul,map_intCast,action J σ]
      split <;> simp
    set b := if f v then -c else c
    change ‖v (σ (value J σ - b))‖ ≤ _
    have eb : σ b = if bit J σ then -b else b := by
      unfold b
      by_cases hv : f v <;> cases hb : bit J σ <;> simp [hv, ec, hb]
    rw [map_sub σ, eb, value]
    cases bit J σ
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), map_one, map_sub, map_one]; exact h
    · rw [ite_eq_left rfl, ite_eq_left rfl, map_neg, map_one,
        show -1 - -b = -(1-b) by ring, map_neg, norm_neg, map_sub, map_one]
      exact h


theorem exists_prime (E : Env) : ∃ p : Nat.Primes, E.C < p.val ∧ ∀ J e, Letter (E := E) J p e := by
  obtain ⟨p,hp,h,hs⟩ := Newton.find E.rad E.rad_ne E.C
  refine ⟨⟨p,hp⟩, (le_max_left _ _).trans_lt h, fun J e => ?_⟩
  obtain ⟨a,ha,hu,hd⟩ := hs e
  exact letter J _ ((le_max_right _ _).trans_lt h) e ha hu hd

end OAI.NumberTheory.RankCircuits.Collision.Sign
