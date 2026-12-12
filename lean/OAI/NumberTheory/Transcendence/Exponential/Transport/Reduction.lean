module

public import OAI.NumberTheory.Transcendence.Exponential.Transport.Expressions
public import OAI.NumberTheory.Transcendence.Exponential.Transport.Core
public import OAI.NumberTheory.Transcendence.MixedTate.CurveType
public import OAI.NumberTheory.Transcendence.Arith.Diophantine.Transfer
import OAI.NumberTheory.Transcendence.Exponential.Transport.ComposeClosure
import OAI.NumberTheory.Transcendence.Exponential.Transport.ApproxRow
import OAI.NumberTheory.Transcendence.Arith.Diophantine.Dot

/-!
# Reduction of transport to primitives and the core

Besides Core `Transfer` and primitive drives, one Diophantine input:
left comparison coefficients are in the curve period field, so we
can obtain separation from `MixedTate.CurveType`.
-/

namespace OAI.NumberTheory.Transcendence.Exponential.Transport
open Drive Groups Matrix Filter Arith

variable {K : IntermediateField ℚ ℂ} {p : ℕ} [Fact p.Prime]
variable {ι : Type} [DecidableEq ι] [Fintype ι] {X : Pair K p ι}
variable {ρ : qbar →+* ℂ_[p]}

public theorem Pair.transport_of_transportable (h : X.Transportable ρ) :
    X.Transports ρ := by
  intro α A _ _ _ z hz τ hτ C hc
  let β := (algebraMap qbar A ∘ α) ᵥ* (τ⁻¹).val
  have hf {B : Type} [CommRing B] (f : A →+* B) :
      f ∘ β = (f.comp (algebraMap qbar A) ∘ α) ᵥ* ((GeneralLinearGroup.map f τ)⁻¹).val := by
    rw [← map_inv]
    ext
    simp only [β, Function.comp_apply, vecMul, dotProduct, map_sum, map_mul]
    rfl
  have hk : X.rightKernel α τ = familyKernel X.right β := by
    unfold rightKernel familyKernel
    refine iInf_congr fun w => ?_
    have hw := hf w.toRingHom
    rw [show w.toRingHom.comp _ = _ from w.comp_algebraMap] at hw
    exact congrArg (fun a => LinearMap.ker (row X.right a)) hw.symm
  rw [hk]
  apply h α A z hz β _ C hc
  rw [hf, hτ, hz]
  rfl

variable {letter : ∀ {ι : Type} [DecidableEq ι] [Fintype ι], Pair K p ι → Prop}

private lemma extend
    (primitive : ∀ {ι : Type} [DecidableEq ι] [Fintype ι] {X : Pair K p ι},
      letter X → (∀ i j, X.left.P i j ∈ Curves.periodField) ∧ X.Ready ρ)
    (h : IsExpression (@letter) X) :
    (∀ i j, X.left.P i j ∈ Curves.periodField) ∧ X.Ready ρ := by
  induction h with
  | of_letter h => exact primitive h
  | trivial =>
    refine ⟨fun i j => ?_, Pair.ready_trivial⟩
    change (1 : Matrix _ _ ℂ) i j ∈ _
    rw [Matrix.one_apply]
    split
    · exact one_mem _
    · exact zero_mem _
  | sum _ _ hx hy =>
    refine ⟨?_, hx.2.sum hy.2⟩
    rintro (i|i) (j|j)
    · exact hx.1 i j
    · exact zero_mem _
    · exact zero_mem _
    · exact hy.1 i j
  | tens _ _ hx hy =>
    exact ⟨fun i j => mul_mem (hx.1 i.1 j.1) (hy.1 i.2 j.2), hx.2.tens hy.2⟩

variable [FiniteTransfer] [HybridTransfer]

public lemma sep_of_curve (t : MixedTate.CurveType)
    {V : Vertex K ι} (hv : ∀ i j, V.P i j ∈ Curves.periodField) (α : ι → qbar) :
    Sep (row V (qbar.val ∘ α)) := by
  let x := (qbar.val ∘ α) ᵥ* V.P.val
  have hx (j) : x j ∈ Curves.periodField :=
    sum_mem (fun i _ => mul_mem (Curves.periodField.algebraMap_mem (α i)) (hv i j))
  obtain ⟨C, _, h⟩ := ((hasFiniteMeasure_iff_int x).mp (t _ x hx).hasFiniteMeasure).dotProduct
  obtain ⟨e, he⟩ := exists_nat_gt C
  refine ⟨e, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with H hH
  intro v hv'
  have hH' : (2 : ℝ) ≤ H := by exact_mod_cast hH
  have hv'' : ‖v‖ ≤ H := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    simpa using! (Nat.cast_le (α := ℝ)).mpr (hv' i)
  have heq : row V (qbar.val ∘ α) (ivec ℚ v) = x ⬝ᵥ ivec ℂ v := by
    change _ ⬝ᵥ (_ *ᵥ _) = _
    rw [dotProduct_mulVec]
    simp [x, ivec]
    rfl
  rw [heq]
  intro hn
  refine le_trans ?_ (h H hH' v hv'' hn)
  rw [← Real.rpow_natCast, ← Real.rpow_neg (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

public theorem transport_of_primitive (t : MixedTate.CurveType) (core : Transfer) [NumberField K]
    (primitive : ∀ {ι : Type} [DecidableEq ι] [Fintype ι] {X : Pair K p ι},
      letter X → (∀ i j, X.left.P i j ∈ Curves.periodField) ∧ X.Ready ρ)
    (h : IsExpression (@letter) X) :
    X.Transports ρ := by
  obtain ⟨he, hr⟩ := extend primitive h
  exact Pair.transport_of_transportable (transportable_of_transfer X ρ core hr (sep_of_curve t he))

end OAI.NumberTheory.Transcendence.Exponential.Transport
