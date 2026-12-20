module

import Mathlib.RingTheory.Norm.Transitivity
public import OAI.NumberTheory.RankCircuits.LT.CFT.Local.Norm
public import Mathlib.NumberTheory.Padics.PadicNumbers

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT.Local

open NormedSpace FormalMultilinearSeries

variable {K L : Type} [NontriviallyNormedField K] [NontriviallyNormedField L]

variable (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]

include hp in
lemma radius [NormedAlgebra K L] : 0 < (expSeries K L).radius := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hpos : 0 < (p : ℝ) := zero_lt_one.trans hp'
  let r : NNReal := ⟨(p : ℝ)⁻¹, by positivity⟩
  have hr : 0 < (r : ENNReal) := ENNReal.coe_pos.mpr (NNReal.coe_pos.mp (inv_pos.mpr hpos))
  refine hr.trans_le (le_radius_of_bound _ 1 (fun n ↦ ?_))
  change ‖ofScalars L (fun n => (n.factorial : K)⁻¹) n‖ * ((p : ℝ)⁻¹)^n ≤ _
  rw [ofScalars_norm, norm_inv, ← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap',
    Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast n.factorial_ne_zero),
    Padic.valuation_natCast, zpow_neg, zpow_natCast, inv_inv, inv_pow,
    ← div_eq_mul_inv, div_le_one (by positivity)]
  exact pow_le_pow_right₀ hp'.le (padicValNat_factorial_le p n)

lemma index_of_cycle
    [NormedAlgebra ℚ_[p] L]
    [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] L]
    [CharZero K] [CompleteSpace K]
    [ProperSpace L] [IsUltrametricDist K] [IsUltrametricDist L]
    (i : K →+* L) (hi : ∀ x, ‖i x‖ = ‖x‖)
    (hip : ∀ x, i (algebraMap ℚ_[p] K x) = algebraMap ℚ_[p] L x)
    (σ : L ≃+* L) (hσ : ∀ x, σ (i x) = i x)
    (d : ℕ) (inj : Function.Injective (fun j : Fin d ↦ σ ^ j.val))
    (dim : Module.finrank ℚ_[p] L = Module.finrank ℚ_[p] K * d)
    (N : L →* K) (norm : ∀ x, i (N x) = ∏ j : Fin d, (σ ^ j.val) x) :
    (Units.map N).range.index = d := by
  let := i.toAlgebra
  let : NormedAlgebra K L := ⟨fun x y => by
    change ‖i x * y‖ ≤ _
    rw [norm_mul, hi]⟩
  have : IsScalarTower ℚ_[p] K L := .of_algebraMap_eq (fun x ↦ (hip x).symm)
  have : Module.Finite K L := .of_restrictScalars_finite ℚ_[p] K L
  have e : Module.finrank K L = d :=
    mul_left_cancel₀ Module.finrank_pos.ne' ((Module.finrank_mul_finrank ℚ_[p] K L).trans dim)
  let g : Gal(L/K) := {σ with commutes' := hσ}
  have pow (j : ℕ) (x : L) : (g ^ j) x = (σ ^ j) x := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', pow_succ']; exact congrArg g ih

  have j : Function.Injective (fun j : Fin d ↦ g ^ j.val) := by
    intro j k h
    refine inj (RingEquiv.ext fun x => ?_)
    exact (pow _ _).symm.trans ((DFunLike.congr_fun h x).trans (pow _ _))
  have equal : Fintype.card Gal(L/K) = Module.finrank K L := by
    apply Nat.le_antisymm AlgEquiv.card_le
    rw [e, ← Fintype.card_fin d]
    exact Fintype.card_le_of_injective _ j
  have : IsGalois K L := IsGalois.of_card_aut_eq_finrank _ _
    ((Fintype.card_eq_nat_card).symm.trans equal)
  have bij := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨j, by rw [equal, Fintype.card_fin, e]⟩
  have norm_eq : N = Algebra.norm K := by
    refine DFunLike.ext _ _ fun x => i.injective ?_
    rw [norm, show i = algebraMap K L from rfl,
      Algebra.norm_eq_prod_automorphisms]
    exact Fintype.prod_bijective _ bij _ _ (fun j ↦ (pow _ x).symm)
  rw [norm_eq]
  refine (cyclic (radius p) g ?_).trans e
  intro h
  obtain ⟨j, rfl⟩ := bij.surjective h
  exact pow_mem (Subgroup.mem_zpowers _) _
