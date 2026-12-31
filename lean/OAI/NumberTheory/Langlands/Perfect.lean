module

public import OAI.NumberTheory.Langlands.Harmonic.Duality
public import OAI.NumberTheory.Langlands.HilbRepDual
public import OAI.RepresentationTheory.Langlands.RealForm
import OAI.NumberTheory.Langlands.HilbRep.Representation

/-!
# Riesz duality for unitary coefficients; antiunitary symmetry
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open InnerProductSpace _root_.TensorProduct Function
open scoped InnerProductSpace

namespace HilbRep

variable {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [BaireSpace G]
    (E : HilbRep G)

/-- Riesz duality for the contragredient coefficient. -/
abbrev riesz : E ≃ₗᵢ⋆[ℂ] E.dual := toDual ℂ E

lemma riesz_inner (v : E) (w : StrongDual ℂ E) :
    ⟪E.riesz v, w⟫_ℂ = w v :=
  E.inner_toDual_left ..

lemma riesz_semiconj (hu : E.Unitary) (g) :
    Semiconj E.riesz (E.ρ g) (E.dual.ρ g) := by
  let U : E →ₗᵢ[ℂ] E := ⟨(E.ρ g).toLinearMap, hu _⟩
  intro v
  refine ContinuousLinearMap.ext fun w => ?_
  change ⟪E.ρ g v, w⟫_ℂ = ⟪v, E.ρ g⁻¹ w⟫_ℂ
  rw [← U.inner_map_map v]
  change _ = ⟪E.ρ g v, E.ρ g (E.ρ g⁻¹ w)⟫_ℂ
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
  rfl

lemma dual_unitary_of_riesz (hu : E.Unitary) : E.dual.Unitary := by
  intro g w
  obtain ⟨v,rfl⟩ := E.riesz.surjective w
  rw [← E.riesz_semiconj hu g _, E.riesz.norm_map, E.riesz.norm_map, hu]

end HilbRep

namespace Harmonic

open RepresentationTheory.Langlands

open CategoryTheory.Langlands.AntiUnit

variable {K : Type*} [Group K] [TopologicalSpace K] (H : Harmonic K) (d : Fin 3)
  (B : OpenSubgroup K) (E : HilbRep (TimeGroup B)) [FiniteDimensional ℂ E]

section Riesz

variable [IsTopologicalGroup K] [BaireSpace (TimeGroup B)]

/-- Integrated product for dual coefficients. -/
def pd (n : ℂ) (x : H.coeff d B E) (y : H.coeff d.rev B E.dual) : ℂ :=
  n * H.pair d E E.dual E.riesz x y

lemma pd_tmul (n : ℂ) (x : H.base d) (v : E) (y : H.base d.rev) (w : StrongDual ℂ E) :
    H.pd d B E n (x ⊗ₜ[ℂ] v) (y ⊗ₜ[ℂ] w) =
      n * (H.cupCoeff d x y * w v) := by
  rw [pd, pair_tmul, E.riesz_inner]

theorem pd_perfect (hu : E.Unitary) {n : ℂ} (hn : n ≠ 0) :
    Perfect (fun (x : H.flow d B E) (y : H.flow d.rev B E.dual) =>
      H.pd d B E n x.val y.val) :=
  H.perfect_field d E E.dual E.riesz (E.riesz_semiconj hu) hn

theorem pd_exp (hu : E.Unitary) {n : ℂ} (hn : n ≠ 0) (s : ℂ) :
    Perfect (fun (x : (H.flow d B E).exponent s) (y : (H.flow d.rev B E.dual).exponent (1-s)) =>
      H.pd d B E n x.val.val y.val.val) :=
  H.perfect_exponent d E E.dual E.riesz (E.riesz_semiconj hu)
    hu (E.dual_unitary_of_riesz hu) s hn

end Riesz

section Center

variable (c : E ≃ₗᵢ⋆[ℂ] E) (hc : ∀ z, Semiconj c (E.ρ z) (E.ρ z))

private theorem center_sq (hi : Involutive c) (x : H.coeff 1 B E) :
    let D : H.coeff 1 B E ≃ₗᵢ⋆[ℂ] H.coeff 1 B E := H.coeffD 1 E E c
    D (D x) = -x := by
  let D : H.coeff 1 B E ≃ₗᵢ⋆[ℂ] H.coeff 1 B E := H.coeffD 1 E E c
  have ht (u : H) (v : E) : D (u ⊗ₜ[ℂ] v) = H.quat.J u ⊗ₜ[ℂ] c v := by
    have h := H.coeffD_tmul 1 E E c u v
    rw [baseD_one] at h
    exact h
  change D (D x) = -x
  change H ⊗[ℂ] E at x
  induction x with
  | add _ _ h h' => rw [map_add, map_add, h, h', neg_add]
  | tmul u v => rw [ht, ht, hi, H.quat.sq, neg_tmul]

include hc in
theorem center_quat (hu : E.Unitary) (hi : Involutive c) :
    Nonempty (QuatStr ((H.flow 1 B E).exponent (1/2))) := by
  let V := H.flow 1 B E
  let D : V ≃ₗᵢ⋆[ℂ] V := H.flowD 1 E E c hc
  have hp : Covariant (V := V) (W := V) D := H.covariant_flowD 1 E E c hc hu
  have hw : V.HasWeight (weight 1) := H.flow_hasWeight 1 B E hu
  have hm := exponent_iff D hp hw hw (1/2)
  rw [show (1:ℂ) - 1/2 = 1/2 by ring] at hm
  exact ⟨⟨restrict D _ _ hm, fun x => Subtype.ext (Subtype.ext
    (H.center_sq B E c hi x.val.val))⟩⟩

/-- fc:flow:parity, phrased directly for a coefficient with an invariant real form. -/
theorem center_quat_of_real (hu : E.Unitary) (C : E →ₗ⋆[ℂ] E)
    (hc' : ∀ z, Semiconj C (E.ρ z) (E.ρ z)) (hi : Involutive C) :
    Nonempty (QuatStr ((H.flow 1 B E).exponent (1/2))) := by
  let ρ := E.rep
  have huo z x y : ⟪ρ z x, ρ z y⟫_ℂ = ⟪x, y⟫_ℂ :=
    (⟨ρ z, hu z⟩ : E →ₗᵢ[ℂ] E).inner_map_map ..
  obtain ⟨d, di, dh⟩ := RealForm.of_conjugation ρ huo C hi hc'
  exact H.center_quat B E d dh hu di

end Center

end Harmonic

end OAI.NumberTheory.Langlands
