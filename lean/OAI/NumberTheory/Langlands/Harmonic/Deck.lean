module

public import OAI.NumberTheory.Langlands.Curry
public import OAI.NumberTheory.Langlands.HarmonicDescent
public import OAI.NumberTheory.Langlands.HilbRep.HarmonicTransfer
public import OAI.NumberTheory.Langlands.Perfect
import OAI.NumberTheory.Langlands.XParity
import OAI.NumberTheory.Langlands.ModeSpan

/-!
# Galois equivariance of the literal identification of exponent and multiplicity spaces; parity with explicit dual input
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open HilbRep TimeGroup Function

variable {K : Type*} [Group K] [TopologicalSpace K]
    (H : Harmonic K) (d : Fin 3)
    {B : OpenSubgroup K}
    (E : HilbRep (TimeGroup B)) [FiniteDimensional ℂ E]

theorem center_quat_of_dual_real (hu : E.Unitary)
    (X : FRep ℂ (TimeGroup B)) (h : E.flowRep.dual.Iso X)
    (c : X ≃ₗ⋆[ℂ] X) (hi : Involutive c) (hc : ∀ g, Function.Commute c (X.ρ g)) :
    Nonempty (QuatStr ((H.flow 1 B E).exponent (1/2))) := by
  obtain ⟨e, he⟩ := hu.flowRep.anti_dual h
  let C : E ≃ₗ⋆[ℂ] E := e.trans (c.trans e.symm)
  apply H.center_quat_of_real B E hu C.toLinearMap
  · intro g x
    change e.symm (c (e (E.flowRep.ρ g x))) = E.flowRep.ρ g (e.symm (c (e x)))
    apply e.injective
    rw [e.apply_symm_apply, he, he, e.apply_symm_apply, hc]
  · intro x
    change e.symm (c (e (e.symm (c (e x))))) = _
    rw [e.apply_symm_apply, hi, e.symm_apply_apply]

variable {A : OpenSubgroup K} (h : A ≤ B)
    {Δ : Type*} [Group Δ] {π : B →* Δ}
    (he : π.ker = relGroup h) (hs : Surjective π)
    (π' : TimeGroup B →* Δ)
    (he' : π'.ker = (subincl h).toMonoidHom.range) (hs' : Surjective π')
    (hc : ∀ k, π' (1, k) = π k) (t : ℝ)

include hc in
theorem lineMultiplicity_deck (g : Δ)
    (u : (H.flow d A (E.fieldRes h)).lineSpace (weight d) t) :
    ∃ v, v.1 = (H.coeff d B E).deck h he hs g u.1 ∧
      H.MDesc d E.flowRep.dual t he' hs' g (H.lineMultiplicity d A (E.fieldRes h) t u) =
        H.lineMultiplicity d A (E.fieldRes h) t v := by
  let V := H.coeff d B E
  have hu : V.deck h he hs g u.1 ∈ (H.flow d A (E.fieldRes h)).lineSpace (weight d) t := by
    intro x
    refine (V.deck_flow h he hs g x u.val).symm.trans ?_
    exact (congrArg (V.deck h he hs g) (u.prop x)).trans (map_smul _ _ _)
  let v := (⟨_, hu⟩ : (H.flow d A (E.fieldRes h)).lineSpace (weight d) t)
  refine ⟨v, rfl, ?_⟩
  obtain ⟨k, rfl⟩ := hs g
  ext w
  rw [← hc]
  refine (H.MDesc_apply d E.flowRep.dual t he' hs' (1, k)
    (H.lineMultiplicity d A (E.fieldRes h) t u) w).trans ?_
  let R := ((H.base d).timeTwist (Complex.I * t)).resTime B
  let z : TimeGroup B := (1, k)
  have hr : R.ρ z = ((H.grade d).resTime B).ρ z := by
    change ((H.base d).timeTwist (Complex.I * t)).ρ (incl B z) =
      ((H.base d).timeTwist (-(weight d : ℂ))).ρ (incl B z)
    rw [timeTwist_ρ, timeTwist_ρ]
    simp [z]
  have hv : (v.val.val : R.tensorFin E) = (R.tensorFin E).ρ z u.val.val := by
    refine (V.deck_apply h he hs k u.val).trans ?_
    change TensorProduct.mapL (((H.grade d).resTime B).ρ z) (E.ρ z) u.val.val =
      TensorProduct.mapL (R.ρ z) (E.ρ z) u.val.val
    rw [hr]
  have curry (w) (u : (H.flow d A (E.fieldRes h)).lineSpace (weight d) t) :
      (H.lineMultiplicity d A (E.fieldRes h) t u) w = R.curry E u.val.val w :=
    LinearMap.congr_fun (H.lineMultiplicity_apply d A (E.fieldRes h) t u) w
  refine (congrArg (R.ρ z) (curry (E.flowRep.dual.ρ z⁻¹ w) u)).trans ?_
  symm
  refine (curry w v).trans ((congrArg (fun x => R.curry E x w) hv).trans ?_)
  have hp := R.curry_pull E z⁻¹ u.val.val w
  rw [inv_inv] at hp
  exact hp

end OAI.NumberTheory.Langlands.Harmonic
