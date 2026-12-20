module

public import OAI.NumberTheory.ShaAV.MX.Path.AdmKit

/-!
# Reversion with scalar differential
-/

public section
noncomputable section

open MvPowerSeries Finsupp OAI.NumberTheory.ShaFiniteness

namespace SAV.MX.Path

variable {σ : Type} {c : ℂ} {f : σ → MvPowerSeries σ ℂ}

/-- Pointed with invertible scalar differential at zero. -/
structure ScalarJet (c : ℂ) (f : σ → MvPowerSeries σ ℂ) : Prop where
  cc i : constantCoeff (f i) = 0
  ne : c ≠ 0
  lin i j : coeff (single j 1) (f i) = c * coeff (single j 1) (X i)

/-- Inverse series for scalar differential. -/
def scalarInverse (c : ℂ) (f : σ → MvPowerSeries σ ℂ) (i : σ) : MvPowerSeries σ ℂ :=
  subst (fun j => c⁻¹ • X j) (revert (fun j => c⁻¹ • f j) i)

namespace ScalarJet

private lemma unip (h : ScalarJet c f) : Unipotent (fun j => c⁻¹ • f j) where
  cc i := by simp [h.cc]
  lin i j := by rw [map_smul, h.lin, smul_eq_mul, inv_mul_cancel_left₀ h.ne]

variable [Finite σ]

private lemma scale : HasSubst (fun j : σ => c⁻¹ • (X j : MvPowerSeries σ ℂ)) :=
  hasSubst_of_constantCoeff_zero (by simp)

lemma hasSubst (h : ScalarJet c f) : HasSubst f :=
  hasSubst_of_constantCoeff_zero h.cc

lemma inverse_hasSubst (h : ScalarJet c f) : HasSubst (scalarInverse c f) := by
  unfold scalarInverse
  simpa using h.unip.revert.hasSubst.comp (scale (c := c))


lemma inverse_cc (h : ScalarJet c f) (i) :
    constantCoeff (scalarInverse c f i) = 0 :=
  (h.inverse_hasSubst.const_coeff i).eq_zero

lemma subst_inverse (h : ScalarJet c f) (i) :
    subst (scalarInverse c f) (f i) = X i := by
  have t := subst_comp_subst_apply h.unip.revert.hasSubst (scale (c := c)) (c⁻¹ • f i)
  rw [h.unip.subst_revert_left, subst_X scale] at t
  change _ = subst (scalarInverse c f) _ at t
  rw [subst_smul h.inverse_hasSubst] at t
  exact smul_right_injective _ (inv_ne_zero h.ne) t.symm

lemma inverse_subst (h : ScalarJet c f) (i) :
    subst f (scalarInverse c f i) = X i := by
  rw [scalarInverse, subst_comp_subst_apply scale h.hasSubst]
  simp only [subst_smul h.hasSubst, subst_X h.hasSubst]
  exact h.unip.subst_revert_right i

lemma adm_inverse [AdmKit] {K : Amb} [NumberField K] (h : ScalarJet c f)
    (hc : c ∈ K) (hf : ∀ i, Adm K (f i)) (i) :
    Adm K (scalarInverse c f i) :=
  (AdmKit.revert h.unip (fun j => (hf j).smul (K.inv_mem hc)) i).subst scale
    (fun _ => (Adm.X _).smul (K.inv_mem hc))

end ScalarJet
end SAV.MX.Path
