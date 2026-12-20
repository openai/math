module

public import OAI.NumberTheory.ShaAV.MX.Path.Scalar
public import OAI.NumberTheory.ShaAV.MX.Path.Curry
public import OAI.NumberTheory.ShaAV.MX.Path.Tracks

/-!
# Change of probe
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness MvPowerSeries

namespace SAV.MX.Path

/-- An admissible reparametrization. -/
structure Change (K : Amb) where
  var : Unit → MvPowerSeries Unit ℂ
  cc (i) : constantCoeff (var i) = 0
  adm (i) : Adm K (var i)
  inv : Unit → MvPowerSeries Unit ℂ
  inv_cc (i) : constantCoeff (inv i) = 0
  inv_adm (i) : Adm K (inv i)
  left (i) : subst var (inv i) = X i
  right (i) : subst inv (var i) = X i

namespace Change

variable {K : Amb} (c : Change K)

def symm : Change K where
  var := c.inv
  cc := c.inv_cc
  adm := c.inv_adm
  inv := c.var
  inv_cc := c.cc
  inv_adm := c.adm
  left := c.right
  right := c.left

@[simp] lemma symm_symm : c.symm.symm = c := rfl

lemma hs : HasSubst c.var :=
  hasSubst_of_constantCoeff_zero c.cc

lemma subst_symm_var (i) : subst c.var (c.symm.var i) = X i :=
  c.left i

lemma symm_subst_var (i) : subst c.symm.var (c.var i) = X i :=
  c.right i

variable (σ : Type)

/-- Probe reparametrization with packet variables present. -/
def extVar : Unit ⊕ σ → MvPowerSeries (Unit ⊕ σ) ℂ :=
  extendInl σ c.var


@[simp] lemma extVar_inl (i) : c.extVar σ (.inl i) = rename Sum.inl (c.var i) := rfl
@[simp] lemma extVar_inr (i) : c.extVar σ (.inr i) = X (.inr i) := rfl

lemma extVar_cc (i) : constantCoeff (c.extVar σ i) = 0 := cc_extendInl c.cc i

variable [Finite σ]

lemma hs_extVar : HasSubst (c.extVar σ) :=
  hasSubst_of_constantCoeff_zero (c.extVar_cc σ)

lemma subst_rename (f : MvPowerSeries Unit ℂ) :
    subst (c.extVar σ) (rename Sum.inl f) = rename Sum.inl (subst c.var f) := by
  rw [rename_eq_subst, subst_comp_subst_apply (.X_comp _) (c.hs_extVar σ),
    rename_eq_subst, subst_comp_subst_apply c.hs (.X_comp _)]
  simp only [Function.comp_apply, subst_X (c.hs_extVar σ), extVar_inl, rename_eq_subst]

lemma subst_symm_extVar (i) : subst (c.extVar σ) (c.symm.extVar σ i) = X i := by
  cases i
  · rw [extVar_inl, subst_rename, subst_symm_var, rename_X]
  rw [extVar_inr, subst_X (c.hs_extVar σ), extVar_inr]

lemma subst_subst_extVar (f : MvPowerSeries (Unit ⊕ σ) ℂ) :
    subst (c.extVar σ) (subst (c.symm.extVar σ) f) = f := by
  rw [subst_comp_subst_apply (c.symm.hs_extVar σ) (c.hs_extVar σ),
    funext (c.subst_symm_extVar σ), subst_self, id_eq]


lemma tracks :
    Tracks (· ≤ ·) ((substAlgHom (R := ℂ) (c.hs_extVar σ)).toLinearMap) := by
  refine Tracks.subst _ le_rfl (fun h₁ h₂ => add_le_add h₁ h₂) ?_
  intro i d hd
  have hdiv : X i ∣ c.extVar σ i := by
    cases i with
    | inr j => rw [extVar_inr]
    | inl u =>
      rw [extVar_inl, ← rename_X]
      apply map_dvd
      refine X_dvd_iff.mpr fun e he => ?_
      rw [show e = 0 from Finsupp.ext (fun _ => he), coeff_zero_eq_constantCoeff_apply, c.cc]
  exact Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (mt (X_dvd_iff.mp hdiv d) hd))

variable [AdmKit] [NumberField K]

lemma extVar_adm (i) : Adm K (c.extVar σ i) := by
  cases i
  · exact (c.adm _).rename _
  · exact Adm.X _

lemma exists_change {f : MvPowerSeries Unit ℂ} (h : Adm K f) (hc : constantCoeff f = 0)
    (hl : coeff (Finsupp.single () 1) f ≠ 0) :
    ∃ c : Change K, c.var = fun _ => f := by
  have hs : ScalarJet _ (fun _ => f) := ⟨fun _ => hc, hl, by rintro ⟨⟩ ⟨⟩; simp [coeff_X]⟩
  exact ⟨⟨(fun _ => f), hs.cc, (fun _ => h), _, hs.inverse_cc,
    hs.adm_inverse (h.mem _) (fun _ => h), hs.inverse_subst, hs.subst_inverse⟩, rfl⟩

end Change
end SAV.MX.Path
