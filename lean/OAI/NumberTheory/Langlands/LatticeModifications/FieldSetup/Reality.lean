module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Formula
import OAI.NumberTheory.Langlands.AdelicHeight
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Equations
import OAI.NumberTheory.Langlands.MGL.WeakApprox

/-! Height and polynomial recognition at infinity. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Langlands

open Matrix Rep Langlands.MGL
open scoped Matrix.Norms.Operator
local notation "mg" => GeneralLinearGroup.map

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)

set_option synthInstance.maxSize 512 in
public lemma recipe_bound :
    ∃ C > (0 : ℝ), ∀ g, ‖(S.Winf g).val‖ ≤ C * height g := by
  let X := Fin S.n → Fin S.n → Arch F
  let l : ((X × X) × X) →ₗ[ℝ] Matrix S.Main S.Main ℝ :=
    S.linearTriple (coeffArch F)
  let f := l.toContinuousLinearMap
  obtain ⟨C,hC,h⟩ := f.isBoundedLinearMap.bound
  refine ⟨C,hC, fun g => ?_⟩
  rw [recipe_real, linear_triple]
  let a (g : MGL S.n (Adele F)) : X := fun i j v => g.val i j v.toPlace
  let b : X := fun i j => if i = j then 1 else 0
  have e : (1 : S.BoxMat (Arch F)) = of b := Matrix.ext fun _ _ => Matrix.one_apply ..
  rw [e]
  refine (h ((a g, a g⁻¹), b)).trans
    (mul_le_mul_of_nonneg_left ?_ hC.le)

  have ha (g) : ‖a g‖ ≤ height g := by
    simp only [X, Arch, pi_norm_le_iff_of_nonneg (height_pos g).le]
    exact fun i j v => (entry_le_groupSize ..).trans (groupSize_le_height g v.toPlace)
  rw [Prod.norm_mk, Prod.norm_mk, max_le_iff, max_le_iff]
  refine ⟨⟨ha g, (ha g⁻¹).trans_eq (height_inv _)⟩, ?_⟩
  simp only [X, Arch, pi_norm_le_iff_of_nonneg (height_pos g).le]
  intro i j v
  dsimp [b]
  split
  · simpa using one_le_height g
  · simpa using (height_pos g).le


open MvPolynomial

private lemma continuous_eval {X ι : Type} [TopologicalSpace X]
    {f : X → ι → ℝ} (h : Continuous f) (P : MvPolynomial ι ℚ) :
    Continuous (fun x => aeval (f x) P) := by
  induction P using MvPolynomial.induction_on with
  | C => simp only [aeval_C]; exact continuous_const
  | add _ _ a b => simp only [map_add]; exact a.add b
  | mul_X _ i a => simp only [map_mul, aeval_X]; exact a.mul ((continuous_apply i).comp h)

public lemma recipe_recognition :
    ∃ ps : Finset (MvPolynomial (S.Main × S.Main) ℚ),
      (∀ P ∈ ps, ∀ g, aeval (fun x => (S.Winf g).val x.1 x.2) P = 0) ∧
      ∀ d : Matrix S.Main S.Main ℚ,
        (∀ P ∈ ps, aeval (fun x => d x.1 x.2) P = 0) →
        d.det = 1 ∧ ∃ g, (S.W (rat g)).val = d.map (algebraMap ℚ _) := by
  let c := (coeffQ F).toRingHom
  obtain ⟨ps,h⟩ := S.triple_equations c (Algebra.leftMulMatrix_injective _)
  refine ⟨ps, fun P hP g => ?_, fun d hd => ?_⟩
  · let f := S.Winf ∘ ofArch
    have hf : Continuous f := S.recipe_embed.continuous
    have e (g) : f (arch g) = S.Winf g :=
      S.recipe_real_congr (arch_ofArch _)
    rw [← e]
    refine (dense_arch_rat _ _).induction_on (arch g)
      (isClosed_eq (continuous_eval ?_ P) continuous_const) (fun u => ?_)

    · fun_prop
    · rw [e, Winf, recipe_rat]
      let a (x : S.Main × S.Main) := (S.triple c u).val x.1 x.2
      have ha : aeval a P = 0 := (h _).mp ⟨u,rfl⟩ P hP
      convert (aeval_algebraMap_apply ℝ a P).trans (by rw [ha, map_zero]) using 3
      funext x
      change Adele.real (algebraMap ℚ _ (a x)) = algebraMap ℚ _ (a x)
      simp
  · obtain ⟨g,rfl⟩ := (h d).mpr hd
    refine ⟨(algebraMap ℚ (Adele ℚ)).injective ?_, g, by rw [recipe_rat]; rfl⟩
    have e := S.recipe_det (rat g)
    rw [recipe_rat] at e
    rw [RingHom.map_det, map_one]
    exact e

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
