module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Seed.PadPoly
public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.PadField
import Mathlib.Data.Multiset.Fintype

/-!
# Split the CRT polynomial and reduce it modulo an arbitrary place.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Seed

open Polynomial _root_.NumberField IsLocalRing

variable {K : Type} [Field K] [NumberField K]

lemma linear_factor {R : Type} [CommRing R] {B : Type} [Fintype B]
    (z : B → R) (b : B) : (∏ i, (X - C (z i))).IsRoot (z b) := by
  rw [IsRoot, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp)

structure Pod (P : Polynomial (𝓞 K)) where
  E : Type
  [field : Field E]
  [numberField : NumberField E]
  f : K →+* E
  B : Type
  [nonempty : Nonempty B]
  [finite : Fintype B]
  z : B → 𝓞 E
  eq : P.map (f.comp (algebraMap (𝓞 K) K)) =
    ∏ i, (X - C (z i : E))

attribute [instance] Pod.field Pod.numberField Pod.finite Pod.nonempty

namespace Pod

variable {P : Polynomial (𝓞 K)} {s : Finset (FinPlace K)}

private lemma into (h : Good s P)
    {E : Type} [Field E] [NumberField E]
    (f : K →+* E)
    (sp : (P.map (f.comp (algebraMap (𝓞 K) K))).Splits) :
    Nonempty (Pod P) := by
  classical
  let q := f.comp (algebraMap (𝓞 K) K)
  let T := P.map q
  let B : Type := T.roots
  let r : B → E := fun i => (i : T.roots)
  have hm := h.monic.map q

  have eq : T = ∏ i, (X - C (r i)) := (sp.eq_prod_roots_of_monic hm).trans (by
    exact congrArg Multiset.prod (T.roots.map_univ (fun x => X - C x)).symm)
  have : Nonempty B := by
    apply Fintype.card_pos_iff.mp
    change 0 < Fintype.card T.roots
    change T.Splits at sp
    rw [Multiset.card_coe, ← sp.natDegree_eq_card_roots, h.monic.natDegree_map]
    exact h.pos
  have int (i : B) : IsIntegral ℤ (r i) := by
    let := q.toAlgebra
    have hz : T.IsRoot (r i) := by
      exact (congrArg (eval (r i)) eq).trans (linear_factor r i)
    apply isIntegral_trans (A:=𝓞 K)
    exact ⟨P, h.monic, (eval_map _ _).symm.trans hz⟩
  exact ⟨{ E := E, f := f, B := B, z := fun i => ⟨_, int i⟩, eq := eq }⟩

theorem exists_pod (h : Good s P) : Nonempty (Pod P) := by
  let Q := P.map (algebraMap (𝓞 K) K)
  let := NumberField.of_module_finite K Q.SplittingField
  apply into h (algebraMap K Q.SplittingField)
  rw [← map_map]
  exact SplittingField.splits Q

variable (D : Pod P)

omit [NumberField K] in
theorem base_change {R : Type} [CommRing R] (σ : D.E →+* R) :
    P.map ((σ.comp D.f).comp (algebraMap (𝓞 K) K)) =
      ∏ i, (X - C (σ (D.z i))) := by
  rw [RingHom.comp_assoc, ← map_map, D.eq, Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C]

theorem small (h : Good s P) (σ : D.E →+* ℂ) (i : D.B) :
    ‖σ (D.z i)‖ ≤ 2 := by
  apply h.small (σ.comp D.f)
  rw [D.base_change σ]
  exact linear_factor (fun i => σ (D.z i)) i

variable {F : Type} [NormedField F] [IsUltrametricDist F]

omit [NumberField K] in
/-- If we lift the base coefficients and roots to the local integers,
we have a factorization over those integers. -/
theorem over (σ : D.E →+* F) (f : 𝓞 K →+* integers F)
    (hf : ∀ x, (f x : F) = σ (D.f x)) (z : D.B → integers F)
    (hz : ∀ i, (z i : F) = σ (D.z i)) :
    P.map f = ∏ i, (X - C (z i)) := by
  apply Polynomial.map_injective (SubringClass.subtype (integers F))
    (SubringClass.subtype_injective _)
  have hh : (SubringClass.subtype (integers F)).comp f =
      (σ.comp D.f).comp (algebraMap (𝓞 K) K) := RingHom.ext hf
  rw [map_map, hh, D.base_change, Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C, SubringClass.coe_subtype, hz]

/-- At v the base residue field embeds into that of the completion. -/
theorem lift (v : FinPlace K) (σ : K →+* F)
    (hσ : ∀ x, ‖σ x‖ = v.toPlace.abv x) :
    ∃ f : 𝓞 K →+* integers F, (∀ x, (f x : F) = σ x) ∧
      ∃ j : 𝓞 K ⧸ v.asIdeal →+* resField F,
        (residue (integers F)).comp f = j.comp (Ideal.Quotient.mk v.asIdeal) := by
  have sm (x : 𝓞 K) : ‖σ x‖ ≤ 1 := (hσ _).trans_le (v.abv_int_le_one x)
  let f : 𝓞 K →+* integers F :=
    (σ.comp (algebraMap (𝓞 K) K)).codRestrict _ sm
  refine ⟨f, fun _ => rfl, Ideal.Quotient.lift _ ((residue _).comp f) ?_, rfl⟩
  intro x hx
  rw [RingHom.comp_apply, residue_eq_zero_iff, integers.mem_maximalIdeal]
  change ‖σ x‖ < 1
  rwa [hσ, v.abv_int_lt_one_iff]

theorem reduced (v : FinPlace K) {n m : ℕ}
    (red : P.map (Ideal.Quotient.mk v.asIdeal) = (X ^ (size v ^ n) - X)^m)
    (g : D.E →+* F) (hg : ∀ x, ‖g (D.f x)‖ = v.toPlace.abv x)
    (sm : ∀ x : 𝓞 D.E, ‖g x‖ ≤ 1) :
    ∃ f : 𝓞 K →+* integers F, (∀ x, (f x : F) = g (D.f x)) ∧
    ∃ z : D.B → integers F, (∀ i, (z i : F) = g (D.z i)) ∧
    ∃ j : 𝓞 K ⧸ v.asIdeal →+* resField F,
      (residue (integers F)).comp f = j.comp (Ideal.Quotient.mk v.asIdeal) ∧
      ∏ i, (X - C (residue (integers F) (z i))) = (X ^ (size v ^ n) - X)^m := by
  obtain ⟨f, hf, j, hj⟩ := lift v (g.comp D.f) hg
  let z (i : D.B) : integers F := ⟨_, sm (D.z i)⟩
  refine ⟨f,hf,z,fun _ => rfl,j,hj,?_⟩
  have h := congrArg (Polynomial.map (residue (integers F))) (D.over g f hf z (fun _ => rfl))
  rw [map_map, hj, ← map_map, red, Polynomial.map_prod] at h
  simpa only [Polynomial.map_pow, Polynomial.map_sub, map_X, map_C] using h.symm

end Pod

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Seed
