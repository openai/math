module

public import OAI.NumberTheory.Transcendence.Deep.N.Jet
public import OAI.NumberTheory.Transcendence.Deep.Gauss.Lift
import OAI.NumberTheory.Transcendence.Deep.N.Depth

/-! # Lipschitz control in the window -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.N
open IntermediateField Polynomial
open Ultrametric

variable {p l : ℕ} [Fact p.Prime]

local notation "K" => PX.K p
local notation "Ω" => PX.C p
local notation "IF" => IntermediateField K Ω
local notation "G" => PX.localGal p

open IsUltrametricDist

section
variable {E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E]
  {x y z : E} {B : ℝ}

lemma add_le_of (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) : ‖x+y‖ ≤ B :=
  (norm_add_le_max ..).trans (max_le hx hy)

lemma sub_le_of (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) : ‖x-y‖ ≤ B := by
  rw [sub_eq_add_neg]
  exact add_le_of hx (by simpa)

lemma trans_le_of (hx : ‖x-y‖ ≤ B) (hy : ‖y-z‖ ≤ B) : ‖x-z‖ ≤ B := by
  simpa using add_le_of hx hy

end

section Power
variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [NormOneClass R]

omit [IsUltrametricDist R] in
lemma short_pow {x : R} (h : ‖x‖ ≤ 1) (n : ℕ) : ‖x^n‖ ≤ 1 :=
  (_root_.norm_pow_le ..).trans (pow_le_one₀ (norm_nonneg _) h)

lemma choose_bound (p : ℕ) [Fact p.Prime] (n i : ℕ) :
    ‖((p^n).choose (i+1) : ℚ_[p])‖ ≤ (↑(i+1 : ℕ) : ℝ) * (p^n : ℝ)⁻¹ := by
  have hp : ‖((p^n : ℕ) : ℚ_[p])‖ = (p^n : ℝ)⁻¹ := by
    rw [Nat.cast_pow,norm_pow,Padic.norm_p,inv_pow]
  have hi := cast_bound p (i+1) (by omega)
  rw [← map_natCast (algebraMap ℚ_[p] (PX.K p)),norm_algebraMap'] at hi
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne (p^n))
  refine le_trans (le_mul_of_one_le_left (norm_nonneg _) hi) ?_
  rw [mul_assoc,mul_comm ‖((i+1 : ℕ) : ℚ_[p])‖,← norm_mul,← Nat.cast_mul,hk,
    ← Nat.add_one_mul_choose_eq,show k+1=p^n from hk.symm,Nat.cast_mul,norm_mul,hp]
  gcongr
  exact mul_le_of_le_one_right (by positivity) (norm_natCast_le_one ..)

lemma norm_gap_pow (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] R]
    {x y : R} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (h : (x-y)^l = 0) (n : ℕ) :
    ‖x^(p^n) - y^(p^n)‖ ≤ l * (p^n : ℝ)⁻¹ := by
  conv_lhs => rw [← sub_add_cancel x y, add_pow]
  rw [Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
    mul_one, add_sub_cancel_right]
  refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
  rcases le_or_gt l (i+1) with hi|hi
  · rw [pow_eq_zero_of_le hi h,zero_mul,zero_mul,norm_zero]
    positivity
  refine (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans ?_)
  · exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) (short_pow hy _)).trans
      (short_pow (sub_le_of hx hy) _))
  rw [← map_natCast (algebraMap ℚ_[p] R),norm_algebraMap']
  exact (choose_bound p n i).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le) (by positivity))

lemma unitLift {F : Type*} [NormedField F] (θ : R →+* F)
    (bound : ∀ x, ‖θ x‖ ≤ ‖x‖)
    (onto : ∀ x, ‖x‖ ≤ 1 → ∃ a, ‖a‖ ≤ 1 ∧ θ a = x)
    (nil : ∀ x, θ x = 0 → IsNilpotent x) :
    Gauss.UnitLift θ where
  bound := bound
  unit a ha hθ := by
    obtain ⟨b,hb,he⟩ := onto (θ a)⁻¹ (by simp [hθ])
    obtain ⟨n,hn⟩ := nil (1-a*b) (by
      rw [map_sub,map_mul,he,mul_inv_cancel₀ (norm_pos_iff.mp (by rw [hθ]; exact zero_lt_one)),
          map_one,sub_self])
    refine ⟨b * ∑ i ∈ Finset.range n, (1-a*b)^i, ?_, ?_⟩
    · refine (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) hb).trans
        (norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_))
      exact short_pow (sub_le_of norm_one.le ((norm_mul_le ..).trans
        ((mul_le_of_le_one_left (norm_nonneg _) ha).trans hb))) _
    · rw [← mul_assoc,mul_comm]
      simpa [hn] using geom_sum_mul_neg (1-a*b) n

end Power

lemma scale_rat (x : Ω) :
    ∃ r : ℚ, ∃ y : Ω, ‖y‖ ≤ 1 ∧ (r:Ω) * y = x ∧ ‖(r:Ω)‖ ≤ p * ‖x‖ := by
  rcases eq_or_ne x 0 with rfl|hx
  · exact ⟨0,0, by simp⟩
  obtain ⟨n,h₁,h₂⟩ := exists_mem_Ioc_zpow (norm_pos_iff.mpr hx) (one_lt_p p)
  let r : ℚ := (p^(n+1))⁻¹
  have hr : ‖(r:Ω)‖ = (p:ℝ)^(n+1) := by
    unfold r
    rw [Rat.cast_inv, Rat.cast_zpow, Rat.cast_natCast,norm_inv,norm_zpow,norm_p,inv_zpow,inv_inv]
  have : 0 < ‖(r:Ω)‖ := hr.symm ▸ (norm_pos_iff.mpr hx).trans_le h₂
  refine ⟨r,x/r, ?_,mul_div_cancel₀ _ (norm_pos_iff.mp this), ?_⟩
  · rwa [norm_div, div_le_one this, hr]
  · rw [hr,mul_comm,zpow_add_one₀ (zero_lt_one.trans (one_lt_p p)).ne']
    exact mul_le_mul_of_nonneg_right h₁.le (by positivity)

namespace Window
variable (W : Window p l)

lemma ker_nil (x : W.R) (h : W.θ x = 0) : x^l = 0 :=
  Ideal.mem_bot.mp (W.nil ▸ Ideal.pow_mem_pow (RingHom.mem_ker.mpr h) l)

lemma lifts : Gauss.UnitLift W.θ :=
  unitLift W.θ W.bound W.onto (fun x h => ⟨_,W.ker_nil x h⟩)

lemma norm_rat (r : ℚ) : ‖algebraMap ℚ W.R r‖ = ‖(r:Ω)‖ := by
  rw [Subsingleton.elim (algebraMap ℚ W.R)
    ((algebraMap ℚ_[p] W.R).comp (algebraMap ℚ ℚ_[p])),
    RingHom.comp_apply,norm_algebraMap',
    ← norm_algebraMap' Ω, ← IsScalarTower.algebraMap_apply]
  rfl

lemma small (x : Ω) : ∃ a, W.θ a = x ∧ ‖a‖ ≤ p * ‖x‖ := by
  obtain ⟨r,y,hy,rfl,hr⟩ := scale_rat x
  obtain ⟨a,ha,rfl⟩ := W.onto y hy
  refine ⟨algebraMap ℚ W.R r * a, ?_, (norm_mul_le ..).trans ?_⟩
  · rw [map_mul, ← RingHom.comp_apply, Subsingleton.elim (W.θ.comp _) (algebraMap ℚ Ω)]
    rfl
  · rw [W.norm_rat]
    exact (mul_le_of_le_one_right (norm_nonneg _) ha).trans hr

lemma surj : Function.Surjective W.θ := fun x => (W.small x).imp fun _ h => h.1

lemma θ_t (w) : W.θ (W.t w) = 0 := (W.ker w _).mpr dvd_rfl
lemma t_nil (w) : W.t w ^ l = 0 := W.ker_nil _ (W.θ_t w)

lemma tx_pow (w j n) : W.tx w (j+n) ^ p^n = W.tx w j := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',pow_mul, ← Nat.add_assoc,W.tx_succ,ih]

lemma tx_lip {w v : Pair p} {j n} (h : w.Near v (j+n)) :
    ‖W.tx w j - W.tx v j‖ ≤ l * (p^n : ℝ)⁻¹ := by
  rw [← W.tx_pow w j n, ← W.tx_pow v j n]
  exact norm_gap_pow p (W.norm_tx ..) (W.norm_tx ..)
    (W.ker_nil _ (by rw [map_sub, W.θ_tx, W.θ_tx, h.1, sub_self])) n

lemma tz_pow (w j n) : W.tz w (j+n) ^ p^n = W.tz w j := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',pow_mul, ← Nat.add_assoc,W.tz_succ,ih]

lemma tz_lip {w v : Pair p} {j n} (h : w.Near v (j+n)) :
    ‖W.tz w j - W.tz v j‖ ≤ l * (p^n : ℝ)⁻¹ := by
  rw [← W.tz_pow w j n, ← W.tz_pow v j n]
  exact norm_gap_pow p (W.norm_tz ..) (W.norm_tz ..)
    (W.ker_nil _ (by rw [map_sub, W.θ_tz, W.θ_tz, h.2, sub_self])) n

end Window

end OAI.NumberTheory.Transcendence.Deep.N
