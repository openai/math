module
public import OAI.NumberTheory.ShaFiniteness.Op.Division
public import OAI.NumberTheory.RankCircuits.Place.Divisor

/-! # Height bounds and denominator clearance -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.ShaFiniteness.Op
open OAI.NumberTheory.RankCircuits NSA Growth

variable {S : NSA.Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]
variable {A B : Op S K G}

open Divisor Module

variable [NumberField K]

theorem inv_bdd_finite {x : K} {c : ℝ} (hi : IsIntegral ℤ x)
    (ha : ∀ v : Arch K, ‖v x‖ ≤ Real.exp c) (hc : 0 ≤ c) (v : Place K) :
    v.abs (x⁻¹) ≤ Real.exp ((finrank ℚ K : ℝ) * c) := by
  have h : ht x ≤ c := by
    simpa using (cost_arch.mpr ⟨hi,ha⟩).ht_le (by simpa using arch_mono (K := K) hc)
  rw [← ht_inv, ht_eq, deg_def, psum, div_le_iff₀' (show (0:ℝ) < finrank ℚ K by exact_mod_cast finrank_pos)] at h
  refine (cost_bill x⁻¹ v).trans (Real.exp_le_exp.mpr (le_trans ?_ h))
  exact single_le_finsum v (bill x⁻¹).cofinite (bill_nonneg x⁻¹)

theorem inv_bdd {x : Hy K} {c : ℝˢ} (hi : hIntegral x) (ha : archBdd x c) (hc : 0 ≤ c) :
    archBdd x⁻¹ (std (finrank ℚ K : ℝ) * c) ∧
      ∀ (p : Nat.Primes) (v : FinEmb K p), vn v x⁻¹ ≤ hexp (std (finrank ℚ K : ℝ) * c) := by
  constructor
  · standardize with hi ha hc
    exact fun v => inv_bdd_finite hi ha hc (.arch v)
  intro p v
  standardize with hi ha hc
  exact inv_bdd_finite hi ha hc (.fin ⟨p,v⟩)

/-- Uniform (internal places included). -/
@[internal] def AllBdd (A : Op S K G) (c : ℝˢ) : Prop :=
  ★(∀ i j g (v : Place K), v.abs ((A i j).coeff g) ≤ Real.exp c)

theorem AllBdd.arch {c : ℝˢ} (h : A.AllBdd c) : A.Bdd c := by
  standardize with h
  exact fun i j g v => h i j g (.arch v)

private theorem allBdd_cancel {x : Hy K} {c d : ℝˢ} (hx : x ≠ 0) (hi : hIntegral x)
    (ha : archBdd x c) (hc : 0 ≤ c) (hm : (scalar x * A).Integral)
    (hb : (scalar x * A).Bdd d) (hd : 0 ≤ d) :
    A.AllBdd (std (finrank ℚ K : ℝ)*c + d) := by
  standardize with hx hi ha hc hm hb hd
  intro i j g v
  specialize hm i j g
  specialize hb i j g
  simp only [Matrix.diagonal_mul, MonoidAlgebra.coeff_single_one_mul] at hm hb
  rw [←inv_mul_cancel_left₀ hx ((A i j).coeff g), map_mul, Real.exp_add]
  refine mul_le_mul (inv_bdd_finite hi ha hc v) ?_ (v.abs.nonneg _) (Real.exp_nonneg _)
  cases v with
  | arch w => exact hb w
  | fin w => exact (finEmb_norm_le_one w.2 ⟨_,hm⟩).trans (Real.one_le_exp hd)

variable [Nonempty S] {n : ℕˢ}

theorem Rat.allBdd (h : A.Rat n) : ∃ c : ℝˢ, 0 ≤ c ∧ c ≼ (n : ℝˢ) ∧ A.AllBdd c := by
  obtain ⟨x,hx,g,k⟩ := h
  let X := (scalar x : Op S K G)
  refine ⟨_, ?_, ?_, allBdd_cancel hx (integral_scalar_iff.mp g.integral)
    (bdd_scalar_iff.mp X.bdd_logHouse) X.logHouse_nonneg
    k.integral (X*A).bdd_logHouse (X*A).logHouse_nonneg⟩
  · exact add_nonneg (mul_nonneg (by standardize; positivity) X.logHouse_nonneg)
      (X*A).logHouse_nonneg
  · have := g.bound
    have := k.bound
    unfold X
    trop

theorem Rat.bound (h : A.Rat n) : A.logHouse ≼ (n : ℝˢ) := by
  obtain ⟨c,hc,hb,k⟩ := h.allBdd
  have := k.arch.logHouse_le hc
  have := A.logHouse_nonneg
  trop

theorem Rat.good (h : A.Rat n) (hi : A.Integral) : A.Good n := ⟨h.supp, hi, h.bound⟩

variable [Fits S n]

theorem Rat.exists_divAt (h : A.Rat n) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ (p : Nat.Primes) (v : FinEmb K p), A.DivAt n v (-d) := by
  obtain ⟨c, hc, hb, k⟩ := h.allBdd
  have hn := Fits.large S (n := n)
  let d := sts (c / n)
  have hd : HasSt (c / n) d := has_sts (by trop)
  have hn' := cast_pos hn
  have hd0 : 0 ≤ d := (HasSt.zero.le hd).mpr (.of_le (div_nonneg hc hn'.le))
  refine ⟨d+1, by linarith, fun p v => divAt_iff.mpr fun i j g => ?_⟩
  rw [qLog_neg, neg_neg]
  have e : c < qLog n p (d+1) := (div_lt_div_iff_of_pos_right hn').mp
    (hasSt_lt hd (qLog_hasSt hn p (d+1)) (by linarith))
  standardize with k e
  exact (k i j g (.fin ⟨_,v⟩)).trans (Real.exp_le_exp.mpr e.le)

theorem Rat.exists_integralAt (h : A.Rat n) (p : Nat.Primes) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ v : FinEmb K p, (qpow n p d * A).IntegralAt v := by
  obtain ⟨d,hd,k⟩ := h.exists_divAt
  exact ⟨d,hd,fun v => by simpa [DivAt] using k p v⟩

open NumberField

theorem scalar_std_good_cost {x : K} (hx : IsIntegral ℤ x) :
    (scalar (std x) : Op S K G).Good n ∧ (scalar (std x) : Op S K G).cost n ≤ 0 := by
  obtain ⟨c,h⟩ := Finite.exists_le (fun v : Arch K => ‖v x‖)
  refine Bdd.good (bdd_scalar (x := std (max c 0)) ?_) (pure_scalar _).supp
    (integral_scalar (by standardize; exact hx)) (st_std_div (Fits.large S) _) le_rfl
  standardize
  intro v
  linarith [h v, le_max_left c (0 : ℝ), Real.add_one_le_exp (max c 0)]

theorem rat_scalar_std (x : K) : (scalar (std x) : Op S K G).Rat n := by
  obtain ⟨⟨a,b⟩,h⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) x
  refine ⟨std ((b.1 : 𝓞 K) : K), ?_, (scalar_std_good_cost b.1.property).1, ?_⟩
  · standardize
    intro e
    exact nonZeroDivisors.ne_zero b.property (Subtype.ext e)
  rw [←scalar_mul, mul_comm, ←std_mul]
  have he : x * ((b.1 : 𝓞 K) : K) = a := h
  rw [he]
  exact (scalar_std_good_cost a.property).1

end OAI.NumberTheory.ShaFiniteness.Op
