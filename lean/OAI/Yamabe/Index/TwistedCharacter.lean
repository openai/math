module

public import OAI.Yamabe.AntiSelfDual.DiracBlock
public import OAI.Yamabe.Index.LiftedCharacter
public import OAI.Yamabe.Monopole.GaugeFactors

namespace OAI

/-! Target character computation for anti-self-dual blocks. -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

noncomputable section

namespace Yamabe.Index.Character

open Monopole Dirac
open scoped NormedInstances Quaternion
local notation "tr" => LinearMap.trace ℝ _

open Module (End)

private lemma tr_piMap {ι M : Type} [Fintype ι] [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M]
    (a : ι → End ℝ M) :
    tr (LinearMap.pi (fun i => a i ∘ₗ LinearMap.proj i) : End ℝ (ι → M)) =
      ∑ i, tr (a i) := by
  classical
  rw [tr_pi]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  ext x
  simp

public lemma tr_GA (k : K) (g : U) (f : End ℝ GaugeAlgebra)
    (pr : ∀ x i, GaugeAlgebra.pr i (f x) = Sp1.ad (ev (k i) g) (GaugeAlgebra.pr i x))
    (last : ∀ x, GaugeAlgebra.last (f x) = GaugeAlgebra.last x) :
    tr f = nodeTrace k g 0 ^ 2 + nodeTrace k g 1 ^ 2 + nodeTrace k g 2 ^ 2 - 2 := by
  let a (i : Fin 3) := Sp1.adL (ev (k i) g)
  let h : End ℝ (Fin 3 → ImaginaryQuaternion) := LinearMap.pi fun i => a i ∘ₗ LinearMap.proj i
  rw [tr_prod f h LinearMap.id GaugeAlgebra.equiv.toLinearEquiv
    (fun x => Prod.ext (funext (pr x)) (last x)), LinearMap.trace_id,
    Module.finrank_self, Nat.cast_one, tr_piMap a]
  simp only [a, tr_ad, Fin.sum_univ_three, nodeTrace]
  ring

open Manifolds
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ W] in
private lemma source (R : SpinGaugeGroup →G (W ≃L[ℝ] W)) (u : Sp1)
    (hu : R (SpinGaugeGroup.spin (1,u)) = 1) (x : AntiSelfDual.Target W) :
    AntiSelfDual.targetRepresentation SpinGaugeGroup.rot R (SpinGaugeGroup.spin (1,u)) x = x := by
  simp [AntiSelfDual.targetRepresentation, AntiSelfDual.selfDualRepresentation, DualityComponents.rotMap_apply, hu]
  apply Prod.ext _ rfl
  ext i
  rfl

private lemma rot_trace (k : K) (g : U) :
    tr (SpinGaugeGroup.rotRep (together k g)).symm.toLinearMap = χS g := by
  rw [show (SpinGaugeGroup.rotRep (together k g)).symm =
    SpinGaugeGroup.rotRep (together k g⁻¹) from by
      have h : together k g⁻¹ = (together k g)⁻¹ :=
        (eq_inv_of_mul_eq_one_left (by rw [← together_mul, inv_mul_cancel, together_one]))
      rw [h, map_inv]
      rfl]
  rw [tr_E4 _ _ _ (quat_together k g⁻¹)]
  simp [χS]

public lemma hasTargetCharacter_block
    (R : SpinGaugeGroup →G (W ≃L[ℝ] W))
    (b : Gram W) (hb : IsGram b) (hi : ∀ k x y, b (R k x) (R k y) = b x y)
    (k : K) (χ : U → ℝ)
    (src : ∀ u, R (SpinGaugeGroup.spin (1,u)) = 1)
    (trace : ∀ g, χS g * tr (R (together k g)).toLinearMap = χ g) :
    HasTargetCharacter k (AntiSelfDual.block SpinGaugeGroup.rot R b hb hi).flip χ where
  src u := source R u (src u)
  trace g := by
    refine Eq.trans (tr_hom _ (SpinGaugeGroup.rotRep (together k g)).symm.toLinearMap
      (R (together k g)).toLinearMap (fun _ _ => rfl)) ?_
    rw [rot_trace, trace]

end Yamabe.Index.Character

end

end OAI
