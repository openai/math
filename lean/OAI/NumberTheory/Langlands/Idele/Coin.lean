module

public import OAI.NumberTheory.Langlands.AdeleModulus
import OAI.NumberTheory.Langlands.AdeleDecomposition
import OAI.NumberTheory.Langlands.ProductFormula
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Adjusting idèle time in an overlap

Coincide on the left at infinity, on the right over p; then
we may still insert any idèle supported over another prime.
Its powers allow adjusting the time to within fixed tolerance.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands


namespace Idele

open Langlands

open _root_.NumberField Filter Topology Multiplicative

variable {E : Type} [Field E] [NumberField E] (p : Nat.Primes)

private abbrev logSize (x : Idele E) : ℝ := ((time E x)⁻¹).toAdd

private lemma coin :
    ∃ z : Idele E, 0 < logSize z ∧
      (∀ v : InfinitePlace E, eval v.toPlace z = 1) ∧
      ∀ v : FinPlace E, v.p = p → eval v.toPlace z = 1 := by
  obtain ⟨q,hq⟩ := exists_ne p
  obtain ⟨w,rfl⟩ := FinPlace.p_surjective (K := E) q
  obtain ⟨b,hb⟩ := NormedField.exists_one_lt_norm w.toPlace.Comp
  refine ⟨single w.toPlace (Units.mk0 b (norm_pos_iff.mp (zero_lt_one.trans hb))), ?_, ?_, ?_⟩
  · unfold logSize
    rw [toAdd_inv, time_single, localTime_norm, neg_neg]
    exact mul_pos (by exact_mod_cast absDegree_pos _) (Real.log_pos hb)
  · intro v
    exact single_of_ne (by intro h; cases h) _
  · intro v hv
    exact single_of_ne (by intro h; cases h; exact hq hv) _

lemma overlap_time {I : Type*} (u : Filter I) :
    ∃ D : ℝ, 0 < D ∧
      ∀ (x y : I → Idele E) (a b),
        Tendsto x u (𝓝 a) → Tendsto y u (𝓝 b) →
        ∀ h : ℝ, ∃ (z : I → Idele E) (c : Idele E),
          Tendsto z u (𝓝 c) ∧
          |((time E c)⁻¹).toAdd - h| ≤ D ∧
          (∀ i (v : InfinitePlace E), eval v.toPlace (x i) = eval v.toPlace (z i)) ∧
          ∀ i (v : FinPlace E), v.p = p → eval v.toPlace (z i) = eval v.toPlace (y i) := by
  obtain ⟨t,ht,hi,hf⟩ := coin (E := E) p
  refine ⟨logSize t, ht, ?_⟩
  intro x y a b ha hb h
  let c := (parts E).symm (finPart E b, archPart E a)
  let z (i : I) := (parts E).symm (finPart E (y i), archPart E (x i))
  have hz : Tendsto z u (𝓝 c) :=
    (parts E).symm.continuous.continuousAt.tendsto.comp
      (((finPart E).continuous.continuousAt.tendsto.comp hb).prodMk_nhds
        ((archPart E).continuous.continuousAt.tendsto.comp ha))
  obtain ⟨n,h₁,h₂⟩ := (existsUnique_add_zsmul_mem_Ico ht (logSize c) h).exists
  refine ⟨fun i => z i * t ^ n, c * t ^ n, hz.mul tendsto_const_nhds, ?_, ?_, ?_⟩
  · rw [map_mul, map_zpow, mul_inv, ← inv_zpow, toAdd_mul, toAdd_zpow]
    unfold logSize at *
    rw [abs_le]
    constructor <;> linarith
  · intro i v
    rw [map_mul, map_zpow, hi, one_zpow, mul_one]
    simp only [eval_apply,z,parts_symm_infinite,archPart_apply]
  · intro i v hv
    rw [map_mul, map_zpow, hf v hv, one_zpow, mul_one]
    simp only [eval_apply,z,parts_symm_finite,finPart_apply]

end Idele
end OAI.NumberTheory.Langlands
