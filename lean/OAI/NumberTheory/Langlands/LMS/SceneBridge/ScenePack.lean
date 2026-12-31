module

public import OAI.NumberTheory.Langlands.LMS.SceneAPI
public import OAI.NumberTheory.Langlands.BTLamp
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.ArrowSys.ArrowBasic

/-!
# LMS to total scene coordinates
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LMS.SceneBridge

open Arrows

variable {C : Ac.{0}} [Tensor C] [Rows C] {D : Ac.{0}}
variable {S : LMS C} {v : Rows.View C D} {T : Scene D}
variable (b : S.SceneBridge v T)
variable {X : D} {A : Row C} (i : v.Frame X A)

theorem pack_anchor (t : ℝ) : b.pack i (shift 0 t) = T.anchor X t := by
  rw [pack_shift, pack_zero]; rfl

theorem pack_inf (x y : S A) : b.pack i (x ⊓ y) = b.pack i x ⊓ b.pack i y :=
  (b.pack i).map_inf ..

theorem pack_sup (x y : S A) : b.pack i (x ⊔ y) = b.pack i x ⊔ b.pack i y :=
  (b.pack i).map_sup ..

theorem gap_pack (x y : S A) :
    gap (b.pack i x) (b.pack i y) = A.dim * gap x y := by
  rw [gap, ← pack_inf, rk_pack, rk_pack, gap, mul_sub]

theorem dist_pack (x y : S A) :
    dist (b.pack i x) (b.pack i y) = √A.dim * dist x y := by
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [dist_pack_sq, mul_pow, Real.sq_sqrt A.dim_pos.le]

theorem dist_symm (x y : T.P X) :
    dist ((b.pack i).symm x) ((b.pack i).symm y) = (√A.dim)⁻¹ * dist x y := by
  rw [eq_inv_mul_iff_mul_eq₀ (Real.sqrt_pos.mpr A.dim_pos).ne', ← dist_pack b i,
    OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]

theorem uniformContinuous_pack : UniformContinuous (b.pack i) := by
  apply LipschitzWith.uniformContinuous (K := ⟨√A.dim, by positivity⟩)
  exact LipschitzWith.of_dist_le_mul (fun x y => (b.dist_pack i x y).le)

theorem uniformContinuous_symm : UniformContinuous (b.pack i).symm := by
  apply LipschitzWith.uniformContinuous (K := ⟨(√A.dim)⁻¹, by positivity⟩)
  exact LipschitzWith.of_dist_le_mul (fun x y => (b.dist_symm i x y).le)

theorem continuous_pack : Continuous (b.pack i) :=
  (b.uniformContinuous_pack i).continuous

theorem continuous_symm : Continuous (b.pack i).symm :=
  (b.uniformContinuous_symm i).continuous

def packUniform : S A ≃ᵤ T.P X where
  toEquiv := (b.pack i).toEquiv
  uniformContinuous_toFun := b.uniformContinuous_pack i
  uniformContinuous_invFun := b.uniformContinuous_symm i

include b in
theorem complete (X : D) : CompleteSpace (T.P X) := by
  by_cases hx : IsZeroA X
  · have := T.arrow.subsingleton_of_isZero hx
    infer_instance
  · obtain ⟨A, ⟨i⟩⟩ := v.exists_frame hx
    exact (b.packUniform i).completeSpace_iff.mp inferInstance

theorem isLamp_pack_iff (x : S A) : IsLamp (b.pack i x) ↔ IsLamp x := by
  have spec {Y : Type} [Lattice Y] [Ranked Y] [BT Y] [Zero Y] (y : Y) :
      IsLamp y ↔ 0 ≤ y ∧ y ≤ shift 0 1 ∧
        gap y (shift 0 (1/2)) = (rk y - rk (0 : Y)) / 2 :=
    ⟨fun h => ⟨h.nonneg, h.le_one, h.tight⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  rw [spec, spec, ← b.pack_zero i, ← pack_shift, ← pack_shift, gap_pack, rk_pack, rk_pack,
    ← mul_sub, mul_div_assoc, mul_right_inj' A.dim_ne_zero]
  simp

theorem pairing_pack (x y : S A) :
    pairing (b.pack i x) (b.pack i y) = A.dim * pairing x y := by
  rw [pairing, ← b.pack_zero i, dist_pack_sq, dist_pack_sq, dist_pack_sq, pairing]
  ring

theorem pack_interp (x y : S A) (t : ℝ) :
    b.pack i (interp x y t) = interp (b.pack i x) (b.pack i y) t := by
  have ht := le_max_left 0 (min t 1)
  have ht' := max_le zero_le_one (min_le_right t 1)
  rw [← interp_clamp x y t, ← interp_clamp (b.pack i x) _ t]
  apply eq_interp ht ht'
  · rw [dist_pack, dist_pack, dist_interp_left _ _ ht ht', mul_left_comm]
  · rw [dist_pack, dist_pack, dist_interp_right _ _ ht ht', mul_left_comm]

theorem pack_dilate [S.Cone] (x : S A) (t : ℝ) :
    b.pack i (dilate t x) = dilate t (b.pack i x) := by
  have := b.cone inferInstance
  have ht := le_max_right t 0
  rw [← dilate_clamp t x, ← dilate_clamp t (b.pack i x)]
  refine IsRadialPoint.eq ⟨?_, ?_⟩ ht
  · rw [← b.pack_zero i, dist_pack, dist_pack, dist_dilate_zero _ ht, mul_left_comm]
  · rw [← b.pack_zero i, dist_pack, dist_pack, dist_dilate_self _ ht, mul_left_comm]

theorem pack_coneAdd [S.Cone] (x y : S A) :
    b.pack i (coneAdd x y) = coneAdd (b.pack i x) (b.pack i y) := by
  rw [coneAdd, pack_dilate, pack_interp]; rfl

end OAI.NumberTheory.Langlands.LMS.SceneBridge
