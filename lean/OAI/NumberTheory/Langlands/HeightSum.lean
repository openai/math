module

public import OAI.NumberTheory.Langlands.VecHeight

import OAI.NumberTheory.Langlands.AdeleDiscrete
import Mathlib.Algebra.Module.ZLattice.Summable

/-!
# Negative power summability on rational tuples

Clear denominators and inject into a discrete lattice of integral tuples,
with one extra coordinate recording the denominator. This also gives the estimate
on rational invertible matrices.
-/

public section

namespace OAI.NumberTheory.Langlands

open _root_.NumberField

variable {F : Type} [Field F] [NumberField F]

namespace Adele

open Langlands

noncomputable section

variable (F)

private def archMap : 𝓞 F →+ (InfinitePlace F → ℂ) :=
  AddMonoidHom.pi fun v => (v.embedding.comp (algebraMap (𝓞 F) F)).toAddMonoidHom

private def grid (ι : Type) : Submodule ℤ (ι → InfinitePlace F → ℂ) :=
  Submodule.pi Set.univ fun _ => (archMap F).range.toIntSubmodule

private lemma discrete_grid (ι : Type) [Fintype ι] :
    DiscreteTopology (grid F ι) := by
  apply discreteTopology_of_isOpen_singleton_zero
  have he : {x : grid F ι | ‖x‖ < 1} = {0} := by
    refine Set.Subset.antisymm (fun x hx => ?_) (by simp)
    refine Subtype.ext (funext fun i => ?_)
    obtain ⟨a, ha⟩ := x.prop i (Set.mem_univ i)
    have hl (v : InfinitePlace F) : v a < 1 := by
      rw [← v.norm_embedding_eq]
      change ‖archMap F a v‖ < 1
      rw [ha]
      exact (norm_le_pi_norm ..).trans_lt ((norm_le_pi_norm _ i).trans_lt hx)
    have az : a = 0 := by
      by_contra hn
      exact (hl Classical.ofNonempty).not_ge (InfinitePlace.one_le_of_lt_one hn
        fun _ _ => hl _)
    exact ha.symm.trans (az ▸ map_zero _)
  rw [← he]
  exact isOpen_lt continuous_norm continuous_const

variable {F} {ι : Type} [Fintype ι]

private lemma encode (x : ι → F) :
    ∃ z : grid F (Option ι),
      (∀ v, z.val none v ≠ 0) ∧
      (∀ i v, z.val (some i) v = z.val none v * v.embedding (x i)) ∧
      ‖z‖ ≤ vecHeight (fun i => algebraMap F (Adele F) (x i)) ^ 2 := by
  let y : ι → Adele F := fun i => algebraMap F _ (x i)
  obtain ⟨m, hm, hle, hd⟩ := exists_denominator y
  let z : Option ι → InfinitePlace F → ℂ
    | none, _ => m
    | some i, v => m * v.embedding (x i)
  have hz : z ∈ grid F (Option ι) := by
    intro i _
    cases i with
    | none =>
      refine ⟨m, funext fun v => ?_⟩
      change v.embedding (algebraMap (𝓞 F) F m) = m
      rw [map_natCast, map_natCast]
    | some i =>
      obtain ⟨a, ha⟩ : (m : F) * x i ∈ (algebraMap (𝓞 F) F).range := by
        rw [mem_ringOfIntegers_iff]
        intro v
        rw [← Place.norm_algebraMap, map_mul, map_natCast]
        exact hd v i
      refine ⟨a, funext fun v => ?_⟩
      change v.embedding (algebraMap (𝓞 F) F a) = (m : ℂ) * v.embedding (x i)
      rw [ha, map_mul, map_natCast]
  refine ⟨⟨z, hz⟩, fun _ => show (m : ℂ) ≠ 0 from by exact_mod_cast hm.ne',
    fun _ _ => rfl, ?_⟩
  change ‖z‖ ≤ vecHeight y ^ 2
  refine (pi_norm_le_iff_of_nonneg (sq_nonneg _)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (sq_nonneg _)).mpr fun v => ?_
  rw [sq]
  cases i with
  | none =>
    simpa [z] using hle.trans (le_mul_of_one_le_right (vecHeight_pos y).le
      (one_le_vecHeight y))
  | some i =>
    have hv : v (x i) ≤ vecHeight y := by
      rw [show v (x i) = ‖y i v.toPlace‖ from (v.toPlace.norm_algebraMap _).symm]
      exact (norm_le_affHeight ..).trans (affHeight_le_vecHeight y i)
    simpa [z, InfinitePlace.norm_embedding_eq] using
      mul_le_mul hle hv (v.val.nonneg _) (vecHeight_pos _).le

end

lemma exists_summable_vecHeight (F : Type) [Field F] [NumberField F] (ι : Type) [Finite ι] :
    ∃ d : ℕ, Summable (fun x : ι → F =>
      (vecHeight (fun i => algebraMap F (Adele F) (x i)) ^ d)⁻¹) := by
  cases nonempty_fintype ι
  choose z hz he hle using (encode (F := F) (ι := ι))
  let v : InfinitePlace F := Classical.ofNonempty
  have hinj : Function.Injective z := by
    intro x y h
    funext i
    apply v.embedding.injective
    apply mul_left_cancel₀ (hz x v)
    rw [← he x i v, h, he y i v]
  have := discrete_grid F (Option ι)
  let d := Module.finrank ℤ (grid F (Option ι)) + 1
  have hs := (ZLattice.summable_norm_pow_inv (grid F (Option ι)) d
    (Nat.lt_succ_self _)).comp_injective hinj
  refine ⟨2*d, hs.of_nonneg_of_le
    (fun _ => inv_nonneg.mpr (pow_nonneg (vecHeight_pos _).le _)) fun x => ?_⟩
  have hx : z x ≠ 0 := by
    intro h
    exact hz x v (by rw [h]; rfl)
  rw [pow_mul, ← inv_pow]
  exact pow_le_pow_left₀ (inv_nonneg.mpr (sq_nonneg _))
    (inv_anti₀ (norm_pos_iff.mpr hx) (hle x)) _

end Adele

namespace MGL

lemma vecHeight_entries_le {n : ℕ} (g : MGL n (Adele F)) :
    Adele.vecHeight (fun p : Fin n × Fin n => g.val p.1 p.2) ≤ height g :=
  (Adele.placeProd_vecHeight _).le (placeProd_height g) fun v =>
    vecSize_le _ (one_le_groupSize _) fun p => entry_le_groupSize (eval v g) p.1 p.2

lemma exists_summable_height (n : ℕ) (F : Type) [Field F] [NumberField F] :
    ∃ d : ℕ, Summable (fun g : MGL n F => (height (rat g) ^ d)⁻¹) := by
  obtain ⟨d, hd⟩ := Adele.exists_summable_vecHeight F (Fin n × Fin n)
  have hi : Function.Injective (fun g : MGL n F => fun p : Fin n × Fin n => g.val p.1 p.2) :=
    fun _ _ h => Units.ext (Matrix.ext fun i j => congrFun h (i,j))
  refine ⟨d, (hd.comp_injective hi).of_nonneg_of_le
    (fun _ => inv_nonneg.mpr (pow_nonneg (height_pos _).le _)) fun g => ?_⟩
  exact inv_anti₀ (pow_pos (Adele.vecHeight_pos _) _)
    (pow_le_pow_left₀ (Adele.vecHeight_pos _).le (vecHeight_entries_le (rat g)) _)

end MGL
end OAI.NumberTheory.Langlands
