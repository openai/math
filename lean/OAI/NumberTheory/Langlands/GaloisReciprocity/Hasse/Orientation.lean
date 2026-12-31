module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Archive

/-!
# Changing the complex orientation in hasse-arch
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse

open Langlands

open _root_.NumberField InfinitePlace Langlands.NumberField.InfinitePlace

variable {F E : Type} [Field F] [NumberField F] [Field E]

theorem B.orientations (v : InfinitePlace F) (θ : F →+* ℂ) :
    mk θ = v ↔ B.η v = θ ∨ B.Opp (B.η v) θ := by
  have hm : mk (B.η v) = v := by
    ext x
    change ‖archEmb v.Comp (algebraMap F _ x)‖ = _
    rw [(isometry_archEmb _).norm_map_of_map_zero (map_zero _), Place.norm_algebraMap]
    rfl
  refine Iff.trans (show mk θ = v ↔ mk (B.η v) = mk θ by rw [hm, eq_comm]) ?_
  exact mk_eq_iff

namespace System

variable (L : System F E) (σ : E →+* ℂ) (m : ℕ) {η θ : F →+* ℂ}

private def barEquiv (g : B.Opp η θ) : L.Betti σ m η ≃ₗ[ℂ] L.Betti σ m θ :=
  LinearEquiv.ofLinearMap (L.bar σ m g) (L.bar σ m g.symm)
    (LinearMap.ext (L.bar_sq _ _ g.symm)) (LinearMap.ext (L.bar_sq _ _ g))

variable [BettiDecomp]

theorem parameter_opposite (v : InfinitePlace F) (hv : absDegree v.Comp ≠ 1)
    (g : B.Opp (B.η v) θ) (P : Param (LocalWeil v.Comp)) :
    L.Parameter σ m v P ↔ ∃ e : L.Betti σ m θ ≃ₗ[ℂ] P.rep,
      ∀ a x, x ∈ (L.colors σ m θ).sector a → ∀ z : ℂˣ,
        P.rep.ρ (LocalWeil.ofComplex v.Comp (star z)) (e x) =
          ((z:ℂ)^(-a) * (star (z:ℂ))^(a-m)) • e x := by
  constructor
  · rintro ⟨e,h,-⟩
    refine ⟨(L.barEquiv σ m g.symm).trans e, fun a x hx z => ?_⟩
    have H := h _ _ (L.swap σ m g.symm a x hx) (star z)
    rw [show (star z : ℂˣ).val = star (z:ℂ) from rfl, star_star, neg_sub,
      show (m:ℤ)-a-m = -a by ring, mul_comm] at H
    exact H
  · rintro ⟨e,h⟩
    refine ⟨(L.barEquiv σ m g).trans e, fun a x hx z => ?_, fun hh => (hv hh).elim⟩
    have H := h _ _ (L.swap σ m g a x hx) (star z)
    rw [star_star, show (star z : ℂˣ).val = star (z:ℂ) from rfl, star_star, neg_sub,
      show (m:ℤ)-a-m = -a by ring, mul_comm] at H
    exact H

end System
end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
