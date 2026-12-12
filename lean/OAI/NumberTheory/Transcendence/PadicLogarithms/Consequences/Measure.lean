module
public import OAI.NumberTheory.Transcendence.PadicLogarithms.Spec.Algebraic
public import OAI.NumberTheory.Transcendence.PadicLogarithms.Spec.Specialization
public import OAI.NumberTheory.Transcendence.PadicLogarithms.LocalLaw
public import OAI.NumberTheory.Transcendence.Arith.Diophantine.Transfer
import OAI.NumberTheory.Transcendence.PadicLogarithms.Consequences.Reduction
import OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Exp
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic

/-!
# Diophantine measures for logarithms

The `LocalLaw` input gives even power-law bounds for small-disc logarithms
of multiplicatively independent elements. By rescaling, the same holds on
any linearly independent family of logarithms. We deduce finite Diophantine
type on **all** logarithms of algebraic numbers.

This implies the weaker headline integer measure and its version with
algebraic coefficients. As in the latter's norm argument, this uses
arithmetic transfer (here shared with other papers).
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms
open PadicComplex MvPolynomial Arith

@[expose] public def LogsFiniteType : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], FiniteDiophantineType (logs p)

section FiniteType

variable {p : ℕ} [hp : Fact p.Prime]

/-- A nonzero algebraic-number logarithm to avoid empty/dimension-zero edge cases
in applying the local law. -/
public lemma exists_nonzero_log (p : ℕ) [hp : Fact p.Prime] :
    ∃ z ∈ logs p, z ≠ 0 := by
  let n := 1 + p^2
  have hn : ‖(n : ℂ_[p])-1‖ = ((p : ℝ)⁻¹)^2 := by
    simp only [n, Nat.cast_add, Nat.cast_one, Nat.cast_pow, add_sub_cancel_left, norm_pow]
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have h : ‖(n : ℂ_[p])-1‖ < expRadius p := by
    rw [hn]
    apply lt_of_lt_of_le _ (inv_p_le_expRadius _)
    rw [sq]
    exact mul_lt_of_lt_one_left (by positivity) (inv_lt_one_of_one_lt₀ hp1)
  refine ⟨_, ⟨n, Nat.cast_ne_zero.mpr (by unfold n; omega), ?_, rfl⟩, ?_⟩
  · exact mem_algebraicClosure_iff.mp (natCast_mem _ _)
  · rw [← norm_pos_iff, norm_log h, hn]
    positivity

public theorem LogsFiniteType.assemblyStep : LocalLaw → FiniteTransfer → LogsFiniteType := by
  intro h ft p hp ι _ x hx
  obtain ⟨z,hz,hne⟩ := exists_nonzero_log p
  let S := insert z (Set.range x)
  obtain ⟨b,hb,hspan,hlin⟩ := exists_linearIndependent ℚ S
  have := ((Set.finite_range x).insert z |>.subset hb).fintype
  have hbne : b.Nonempty := by
    by_contra! he
    have : z ∈ Submodule.span ℚ b := hspan.symm ▸ Submodule.subset_span (Set.mem_insert _ _)
    simp [he, hne] at this
  have := hbne.coe_sort
  let e := (Fintype.equivFin b).symm
  have he (i) : (e i).val ∈ logs p := Set.insert_subset hz (Set.range_subset_iff.mpr hx) (hb (e i).property)
  choose a ane aalg ha using he
  have hi : LinearIndependent ℚ (log ∘ a) := by
    rw [show log ∘ a = _ from funext ha]
    exact hlin.comp _ e.injective
  obtain ⟨m,hm,hbound⟩ := rescale_bound h Fintype.card_pos a ane aalg hi
  let y i := (m i : ℂ_[p]) * log (a i)
  have hy : HasFiniteMeasure y := by
    apply (hasFiniteMeasure_iff_int _).mpr
    intro d
    obtain ⟨C,hC,hbnd⟩ := hbound d
    exact ⟨C,hC, fun H hH f hd hc hv =>
      hbnd H hH f (fun h => hv (by rw [h,map_zero])) hd hc⟩
  let K := IntermediateField.adjoin ℚ (Set.range y)
  have heb (i) : (e i).val ∈ K := by
    have hm' : (m i : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (hm i).ne'
    rw [← ha, ← inv_mul_cancel_left₀ hm' (log (a i))]
    exact K.mul_mem (K.inv_mem (natCast_mem K _))
      (IntermediateField.subset_adjoin ℚ (Set.range y) (Set.mem_range_self i))
  have hsub : Submodule.span ℚ S ≤ K.toSubalgebra.toSubmodule := by
    rw [← hspan, Submodule.span_le]
    intro t ht
    simpa using heb (e.symm ⟨t, ht⟩)
  exact hy.fdt_adjoin _ _ (fun i => hsub (Submodule.subset_span (Set.mem_insert_of_mem _
    (Set.mem_range_self i))))

end FiniteType

open Filter in
private lemma weaken (C : ℝ) :
    ∃ H₀ : ℝ, ∀ H, H₀ ≤ H → 2 ≤ H ∧
      ∀ r : ℝ, H ^ (-C) ≤ r → -Real.logb 2 r ≤ (2 : ℝ) ^ (Real.logb 2 H ^ (1 : ℝ)) := by
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 2, (Real.isLittleO_log_id_atTop.const_mul_left
    (C / Real.log 2)).bound zero_lt_one] with H hH hlog
  refine ⟨hH, fun r hr => ?_⟩
  have hH0 : 0 < H := by linarith
  rw [Real.rpow_one, Real.rpow_logb (by norm_num) (by norm_num) hH0]
  apply le_trans (neg_le_neg (Real.logb_le_logb_of_le (by norm_num) (by positivity) hr))
  rw [Real.logb, Real.log_rpow hH0, neg_mul, neg_div, neg_neg, ← div_mul_eq_mul_div]
  rw [id_eq, Real.norm_of_nonneg hH0.le, one_mul] at hlog
  exact (le_abs_self _).trans hlog

public theorem MeasureBound.assemblyStep :
    LogsFiniteType → Independence → FiniteTransfer → MeasureBound := by
  intro h hi ft p hp ι _ a ane aalg hlin k _
  have hm := h p _ (log ∘ a) (fun i => ⟨_, ane i, aalg i, rfl⟩)
  obtain ⟨C,_,hb⟩ := ((hasFiniteMeasure_iff_int _).mp hm) k
  obtain ⟨H₀,h₀⟩ := weaken C
  refine ⟨1,zero_lt_one,H₀, fun H hH A hne hd hc => ?_⟩
  have hai : AlgebraicIndependent ℤ (log ∘ a) :=
    (hi p _ a ane aalg hlin).restrictScalars (FaithfulSMul.algebraMap_injective _ _)
  have hv := mt (algebraicIndependent_iff.mp hai A) hne
  exact ⟨hv, (h₀ H hH).2 _ (hb H (h₀ H hH).1 A hd hc hv)⟩

private lemma coeff_estimates
    {K L : Type} [Field K] [Field L] [NumberField K] [CharZero L] (σ : K →+* L) (x : K)
    {H : ℝ} (hH : 0 < H) (hx : Height.mulHeight₁ x ≤ H ^ Module.finrank ℚ K) (D : ℕ)
    (hd : Module.finrank ℚ K ≤ D) :
    (minpoly ℚ (σ x)).natDegree ≤ D ∧ Real.exp (height (σ x)) ≤ H := by
  constructor
  · rw [show minpoly ℚ (σ x) = _ from minpoly.algHom_eq σ.toRatAlgHom σ.injective x]
    exact (minpoly.natDegree_le x).trans hd
  · rw [height_map, height_eq, ← Real.le_log_iff_exp_le hH, Height.logHeight₁_eq_log_mulHeight₁,
      div_le_iff₀ (Nat.cast_pos.mpr Module.finrank_pos), mul_comm, ← Real.log_pow]
    exact Real.log_le_log (Height.mulHeight₁_pos _) hx

public theorem AlgebraicMeasureBound.assemblyStep :
    LogsFiniteType → Independence → FiniteTransfer →
      AlgebraicMeasureBound := by
  intro h hi ft p hp ι _ a ane aalg hlin k _ D
  have hm := h p _ (log ∘ a) (fun i => ⟨_, ane i, aalg i, rfl⟩)
  obtain ⟨C,_,hb⟩ := hm.individual k D
  obtain ⟨H₀,h₀⟩ := weaken C
  refine ⟨1,zero_lt_one,H₀, ?_⟩
  intro H hH K _ _ σ hD A hne hd hc
  let τ := σ.codRestrict (cpAlg p) (fun x => mem_algebraicClosure_iff.mpr
    (((Algebra.IsIntegral.isIntegral (R := ℚ) x).map σ.toRatAlgHom).isAlgebraic))
  have hval : aeval (log ∘ a) (map τ A) = eval₂ σ (log ∘ a) A :=
    eval₂_map τ _ (algebraMap (cpAlg p) ℂ_[p]) A
  have hv := mt (algebraicIndependent_iff.mp (hi p _ a ane aalg hlin) (map τ A))
    (fun h => hne (map_injective τ τ.injective (h.trans (map_zero _).symm)))
  obtain ⟨hH',hw⟩ := h₀ H hH
  rw [← hval]
  have hdeg : (map τ A).totalDegree ≤ A.totalDegree :=
    Finset.sup_mono (support_map_subset τ A)
  refine ⟨hv, hw _ (hb H hH' _ (hdeg.trans hd) (fun m => ?_) hv)⟩
  rw [coeff_map]
  exact coeff_estimates τ _ (by linarith) (hc m) D hD

end OAI.NumberTheory.Transcendence.PadicLogarithms
