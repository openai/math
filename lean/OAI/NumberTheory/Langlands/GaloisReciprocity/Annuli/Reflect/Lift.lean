module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Reflect.Glass
import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Reflect.Kernel

/-!
# Algebraic constants on discs, compatible with glass
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.NumberTheory.Langlands OAI.ArithmeticGeometry.Langlands.FF Filter Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Reflect

open Disc Paint Polynomial

variable {p : ℕ}[Fact p.Prime][Theory][Theta][Divisors][WittData]
variable [TLaws][PeriodRings][PeriodRingModel][PeriodRealization]

lemma stable {E : Type}[Field E][Algebra ℚ_[p] E][FiniteDimensional ℚ_[p] E]
    (i : E →ₐ[ℚ_[p]] QpBar p) :
    ∀ᶠ a : ℕ in atTop, ∃ g : E →ₐ[ℚ_[p]] Pad p a,
      (∀ x, glass p a (g x) = algebraMap _ _ (i x)) ∧
      ∀ᶠ j in germ p, ∀ x, stir a j (g x) = g x := by
  let b := Field.powerBasisOfFiniteOfSeparable ℚ_[p] E
  let P := minpoly ℚ_[p] b.gen
  let c := (IsScalarTower.toAlgHom ℚ_[p] (QpBar p) (Cp p)).comp i
  have h : aeval (c b.gen) P = 0 := by rw [aeval_algHom_apply, minpoly.aeval, map_zero]

  have d : aeval (c b.gen) (derivative P) ≠ 0 := by
    intro e
    obtain ⟨u, v, t⟩ := (show P.Separable from Algebra.IsSeparable.isSeparable _ b.gen)
    apply (zero_ne_one (α := Cp p))
    have z := congrArg (aeval (c b.gen)) t
    simp [e, h] at z
  filter_upwards [bud_root P _ h d] with a ha
  obtain ⟨y, r, z, f⟩ := ha
  let g := b.lift y z
  have gy : g b.gen = y := b.lift_gen y z
  refine ⟨g, ?_, ?_⟩
  · intro x
    have evg : (ev p a).comp g = c := b.algHom_ext (by rw [AlgHom.comp_apply, gy, r])
    have k : IsIntegral ℚ_[p] x := Algebra.IsIntegral.isIntegral _
    apply sub_eq_zero.mp
    by_contra diff
    have int : IsIntegral ℚ_[p] (glass p a (g x) - algebraMap _ _ (i x)) :=
      ((k.map g).map (glass p a)).sub
        ((k.map i).map (IsScalarTower.toAlgHom ℚ_[p] (QpBar p) (BdRPlus p)))
    apply ((int.isUnit diff).map (BdRPlus.theta p)).ne_zero
    rw [map_sub, theta_glass, BdRPlus.theta_bar, ← AlgHom.comp_apply, evg]
    exact sub_self _
  · filter_upwards [f] with j hj x
    exact DFunLike.congr_fun
      (show (stir a j).comp g = g from b.algHom_ext (by rw [AlgHom.comp_apply, gy, hj])) x

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Reflect
