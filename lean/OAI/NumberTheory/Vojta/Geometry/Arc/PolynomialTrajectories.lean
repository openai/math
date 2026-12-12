module

public import OAI.NumberTheory.Vojta.Geometry.Arc.HorizontalDerivations
public import OAI.NumberTheory.Vojta.Geometry.Arc.TensorEvaluation
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Vojta.ValuativeCriterion

/-!
# No primitive polynomial trajectories

The negative twist and the valuative bounds rule out nonconstant
polynomial trajectories avoiding the boundary.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Arc.Data
open Module
variable {k F ι α : Type} [Field k] [Field F] [Algebra k F] (S : Data k F ι α)
open Polynomial hiding map_ne_zero
open scoped RatFunc

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "J" => algebraMap K[X] K⟮X⟯
local notation "ιK" => algebraMap K K⟮X⟯

private lemma everywhere (z : K⟮X⟯)
    (hz : ∀ R : ValuationSubring K⟮X⟯, (∀ a, ιK a ∈ R) → z ∈ R) :
    ∃ a : K, ιK a = z := by
  change z ∈ (⊥ : IntermediateField K K⟮X⟯)
  exact (isIntegral_of_mem_valuationSubrings K z hz).mem_intermediateField_of_minpoly_splits
    ((IsAlgClosed.splits _).map _)

private lemma degree_of_dvd (P : ι → K[X])
    (hprim : ¬ ∃ a : K, ∀ i ∈ S.B, (P i).eval a = 0)
    (f : K[X]) (hf : ∀ i ∈ S.B, f ∣ P i) : degree f = 0 := by
  by_contra hn
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root f hn
  exact hprim ⟨a, fun i hi => ha.dvd (hf i hi)⟩

private lemma prim_ideal (P : ι → K[X])
    (hprim : ¬ ∃ a : K, ∀ i ∈ S.B, (P i).eval a = 0) :
    Ideal.span (P '' S.B) = ⊤ := by
  obtain ⟨⟨f, hf⟩⟩ := (inferInstance : (Ideal.span (P '' S.B)).IsPrincipal)
  change _ = Ideal.span {f} at hf
  rw [hf, Ideal.span_singleton_eq_top, isUnit_iff_degree_eq_zero]
  apply S.degree_of_dvd P hprim
  intro i hi
  rw [← Ideal.mem_span_singleton, ← hf]
  exact Ideal.subset_span ⟨i, hi, rfl⟩

variable [Algebra k K]

section Evaluation
variable (φ : F →ₐ[k] K⟮X⟯) (P : ι → K[X])
  (hone : algebraMap K[X] K⟮X⟯ (P S.one) ≠ 0)
  (hx : ∀ i, φ (S.x i) = algebraMap K[X] K⟮X⟯ (P i) / algebraMap K[X] K⟮X⟯ (P S.one))
  (hprim : ¬ ∃ a : K, ∀ i ∈ S.B, (P i).eval a = 0)
include hone hx hprim

private lemma avoid (R : ValuationSubring K⟮X⟯) (hR : ∀ a, ιK a ∈ R)
    (ht : RatFunc.X ∈ R) (v : α) (hv : ∀ z, z ∈ S.O v ↔ φ z ∈ R) :
    S.x (S.p v) / S.x (S.q v) ∈ S.O v := by
  have aux (f : K[X]) : J f / J (P (S.q v)) ∈ R := by
    have hm : f ∈ Submodule.span K[X] (P '' S.B) :=
      show f ∈ Ideal.span (P '' S.B) from (S.prim_ideal P hprim).symm ▸ Submodule.mem_top
    refine Submodule.span_induction (p := fun f _ => J f / J (P (S.q v)) ∈ R) ?_ ?_ ?_ ?_ hm
    · intro f hf
      obtain ⟨i, hi, rfl⟩ := hf
      have h := S.xq_pivot v i hi
      rw [hv, map_div₀, hx, hx, div_div_div_cancel_right₀ hone] at h
      exact h
    · rw [map_zero, zero_div]; exact zero_mem _
    · intro _ _ _ _ h h'
      rw [map_add, add_div]; exact add_mem h h'
    · intro a _ _ h
      rw [smul_eq_mul, map_mul, mul_div_assoc]
      exact mul_mem (poly_mem R hR ht a) h
  rw [hv, map_div₀, hx, hx, div_div_div_cancel_right₀ hone]
  exact aux _

variable (d : Fin S.d → Derivation k K⟮X⟯ K⟮X⟯)
  (hd : ∀ j, ∃ d', Horizontal d' (d j))
  (w : α)
include hd

private lemma eval_bound (R : ValuationSubring K⟮X⟯) (hR : ∀ a, ιK a ∈ R) :
    ∃ v, (∀ z, z ∈ S.O v → φ z ∈ R) ∧
      S.eval φ d w / φ (S.h v) ^ S.N ∈ R := by
  have hb (a : k) : algebraMap k F a ∈ R.comap φ.toRingHom := by
    change φ _ ∈ R
    rw [φ.commutes, IsScalarTower.algebraMap_apply k K K⟮X⟯]
    exact hR _
  obtain ⟨v, hv⟩ := S.cover _ hb
  have hv' (z) : z ∈ S.O v ↔ φ z ∈ R := by rw [hv]; rfl
  have hm := fun z => (hv' z).mp
  refine ⟨v, hm, ?_⟩
  rw [S.eval_eq φ d w v]
  apply S.eval_mem _ _ _ _ hm
  intro j i
  obtain ⟨d', hj⟩ := hd j
  by_cases ht : RatFunc.X ∈ R
  · have hi := S.y_inv_mem v i (S.avoid φ P hone hx hprim R hR ht v hv')
    rw [div_eq_mul_inv, ← map_inv₀]
    exact mul_mem (hj.finite R hR ht (hm _ (S.y_mem v i))) (hm _ hi)
  · exact hj.infinity R hR ht ((map_ne_zero φ).mpr (S.y_ne v i))

private lemma const (hN : 0 < S.N) (he : S.eval φ d w ≠ 0) (z : F) :
    ∃ a, ιK a = φ z := by
  obtain ⟨n, c, -, hc, hm⟩ := S.big (Set.finite_singleton z)
  let u := S.eval φ d w ^ n * φ c ^ S.N
  have hu : u ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ he) (pow_ne_zero _ ((map_ne_zero φ).mpr hc))
  have hub (R : ValuationSubring K⟮X⟯) (hR : ∀ a, ιK a ∈ R) :
      u ∈ R ∧ u * φ z ∈ R := by
    obtain ⟨v, hw, hb⟩ := S.eval_bound φ P hone hx hprim d hd w R hR
    let s := S.h v ^ n * c
    have heq : u = (S.eval φ d w / φ (S.h v) ^ S.N) ^ n * φ s ^ S.N := by
      have hn := (map_ne_zero φ).mpr (S.h_ne v)
      unfold u s
      rw [map_mul, map_pow, div_pow, mul_pow, pow_right_comm _ n S.N]
      field_simp
    have hs := hw s (hm v).1
    rw [heq]
    refine ⟨mul_mem (pow_mem hb _) (pow_mem hs _), ?_⟩
    rw [mul_assoc, ← congrArg (fun m => φ s ^ m) (Nat.succ_pred_eq_of_pos hN), pow_succ,
      mul_assoc _ (φ s), ← map_mul]
    exact mul_mem (pow_mem hb _) (mul_mem (pow_mem hs _) (hw _ ((hm v).2 z rfl)))
  obtain ⟨a, ha⟩ := everywhere _ fun R hR => (hub R hR).1
  obtain ⟨b, hb⟩ := everywhere _ fun R hR => (hub R hR).2
  exact ⟨b / a, by rw [map_div₀, ha, hb, mul_div_cancel_left₀ _ hu]⟩

end Evaluation

variable [CharZero K] [Algebra F K] [IsScalarTower k F K] (φ : F →ₐ[k] K⟮X⟯)

omit [IsAlgClosed K] [CharZero K] in
private lemma spec_all (hs : ∀ i, SpecZero (φ (S.x i)) (algebraMap F K (S.x i))) (z : F) :
    SpecZero (φ z) (algebraMap F K z) := by
  have hm : z ∈ IntermediateField.adjoin k (Set.range S.x) := by rw [S.gen]; trivial
  induction hm using IntermediateField.adjoin_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    exact hs i
  | algebraMap a =>
    rw [φ.commutes, IsScalarTower.algebraMap_apply k K K⟮X⟯,
      ← IsScalarTower.algebraMap_apply k F K]
    exact SpecZero.const _
  | add _ _ _ _ h h' =>
    rw [map_add, map_add]
    exact h.add h'
  | mul _ _ _ _ h h' =>
    rw [map_mul, map_mul]
    exact h.mul h'
  | inv x _ h =>
    by_cases hx : x = 0
    · rwa [hx, inv_zero, ← hx]
    rw [map_inv₀, map_inv₀]
    exact h.inv ((map_ne_zero _).mpr hx)

omit [IsAlgClosed K] in
private lemma nonzero_eval (hs : ∀ i, SpecZero (φ (S.x i)) (algebraMap F K (S.x i))) (w : α) :
    ∃ d : Fin S.d → Derivation k K⟮X⟯ K⟮X⟯,
      (∀ j, ∃ d', Horizontal d' (d j)) ∧ S.eval φ d w ≠ 0 := by
  have h := S.spec_all φ hs
  obtain ⟨d₀, hn : S.t d₀ ≠ 0⟩ := DFunLike.ne_iff.mp S.t_ne
  choose d' hd' using fun j => exists_deriv_extend K (d₀ j)
  choose d hd using fun j => exists_horizontal (d' j)
  refine ⟨d, fun j => ⟨_, hd j⟩, SpecZero.ne_zero ?_ ((map_ne_zero (algebraMap F K)).mpr hn)⟩
  rw [eval, S.expand w, map_sum]
  refine SpecZero.sum fun i => ?_
  rw [map_mul, map_prod]
  refine SpecZero.mul (SpecZero.prod fun j => ?_) (h _)
  rw [map_div₀, ← hd' j]
  exact ((hd j).specialize (h _)).div (h _) ((map_ne_zero _).mpr (S.y_ne _ _))

theorem primitive_constant (P : ι → K[X])
    (h0 : ∀ i, (P i).eval 0 = algebraMap F K (S.x i))
    (hx : ∀ i, φ (S.x i) = J (P i) / J (P S.one))
    (hprim : ¬ ∃ a : K, ∀ i ∈ S.B, (P i).eval a = 0)
    (hN : 0 < S.N) (i : ι) :
    P i = C (algebraMap F K (S.x i)) := by
  have hone : (P S.one).eval 0 = 1 := by rw [h0, S.x_one, map_one]
  have hs1 : SpecZero (J (P S.one)) 1 := hone ▸ SpecZero.poly _
  have hn := hs1.ne_zero one_ne_zero
  have hs j : SpecZero (φ (S.x j)) (algebraMap F K (S.x j)) := by
    rw [hx, ← h0, ← div_one ((P j).eval 0)]
    exact (SpecZero.poly _).div hs1 one_ne_zero
  obtain ⟨w, -⟩ := S.cover ⊤ fun _ => ValuationSubring.mem_top _
  obtain ⟨d, hd, he⟩ := S.nonzero_eval φ hs w
  have ha (j) : P j = P S.one * C (algebraMap F K (S.x j)) := by
    obtain ⟨a, ha⟩ := S.const φ P hn hx hprim d hd w hN he (S.x j)
    have hp : P j = P S.one * C a := by
      apply RatFunc.algebraMap_injective K
      rw [map_mul, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, ha, hx,
        mul_div_cancel₀ _ hn]
    rw [← h0, hp, eval_mul, hone, one_mul, eval_C]
  have hd := S.degree_of_dvd P hprim (P S.one) fun j _ => ⟨_, ha j⟩
  rw [ha, eq_C_of_degree_eq_zero hd, coeff_zero_eq_eval_zero, hone, map_one, one_mul]

end OAI.NumberTheory.Vojta.Geometry.Arc.Data
