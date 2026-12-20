module

public import OAI.NumberTheory.ShaAV.Smooth.Arc
import OAI.NumberTheory.ShaAV.Smooth.ImplicitResidual
import OAI.NumberTheory.ShaAV.MX.Path.Formal

noncomputable section
set_option autoImplicit false

namespace SAV
namespace AV.Params.System

open MvPowerSeries
variable {X : AV} {p : X.Params} {x : X} (S : p.System x)

private lemma unipotent :
    Unipotent (fun i => (S.q i : MvPowerSeries X.ι ℂ)) := by
  constructor
  · intro i
    have h := S.eval_zero i
    rw [MvPolynomial.eval_zero] at h
    exact h
  · intro i j
    rw [coeff_X]
    change AddMonoidAlgebra.coeff _ _ = _
    rw [S.coeff_linear]
    by_cases h : i = j
    · subst i; simp
    · have h' : (Finsupp.single j 1 : X.ι →₀ ℕ) ≠ Finsupp.single i 1 := by
        intro he
        simpa [h] using DFunLike.congr_fun he j
      rw [if_neg h, if_neg h']

private lemma nonempty_solution : Nonempty S.Solution := by
  let r := MvPowerSeries.revert (fun i => (S.q i : MvPowerSeries X.ι ℂ))
  have hr (i) : MvPolynomial.aeval r (S.q i) = MvPowerSeries.X i := by
    rw [← subst_coe]
    exact S.unipotent.subst_revert_left i
  let y (i) := ∑ a, C (S.A i a) * MvPowerSeries.X a
  have hy : HasSubst y := hasSubst_of_constantCoeff_zero (by simp [y])
  let φ := substAlgHom (R := ℂ) hy
  refine ⟨⟨fun i => φ (r i), fun i => ?_, fun i => ?_⟩⟩
  · rw [Aug.res_map, Aug.res_series]
    exact S.unipotent.cc_revert i
  · rw [← MvPolynomial.comp_aeval_apply, hr]
    change substAlgHom hy (MvPowerSeries.X i) = y i
    rw [substAlgHom_apply, subst_X hy]

end AV.Params.System

public instance smoothKit : SmoothKit where
  dim X _ _ hi := X.tangent_dimension hi
  exists_arc p x hx := by
    obtain ⟨S⟩ := AV.Params.nonempty_system hx
    obtain ⟨t⟩ := S.nonempty_solution
    exact t.exists_arc

end SAV
