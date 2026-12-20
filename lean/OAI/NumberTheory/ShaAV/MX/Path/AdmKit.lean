module

public import OAI.NumberTheory.ShaAV.MX.Path.Formal
public import OAI.NumberTheory.ShaAV.MX.Path.Adm

/-!
# Admissible germs form an augmented local algebra

Closure interface, including compositional inversion.
-/

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness MvPowerSeries

namespace SAV

/-- Closure properties of admissible germs. -/
class AdmKit : Prop where
  C {K : Amb} [NumberField K] {σ : Type} [Finite σ] {c : ℂ} :
    c ∈ K → Adm K (C c : MvPowerSeries σ ℂ)
  X {K : Amb} [NumberField K] {σ : Type} [Finite σ] (i : σ) :
    Adm K (X i)
  add {K : Amb} [NumberField K] {σ : Type} [Finite σ] {f g : MvPowerSeries σ ℂ} :
    Adm K f → Adm K g → Adm K (f + g)
  mul {K : Amb} [NumberField K] {σ : Type} [Finite σ] {f g : MvPowerSeries σ ℂ} :
    Adm K f → Adm K g → Adm K (f * g)
  inverse {K : Amb} [NumberField K] {σ : Type} [Finite σ] {f : MvPowerSeries σ ℂ} :
    Adm K f → Adm K (Ring.inverse f)
  subst {K : Amb} [NumberField K] {σ τ : Type} [Finite σ] [Finite τ]
      {f : MvPowerSeries σ ℂ} {a : σ → MvPowerSeries τ ℂ} :
    Adm K f → HasSubst a → (∀ i, Adm K (a i)) → Adm K (subst a f)
  revert {K : Amb} [NumberField K] {σ : Type} [Finite σ]
      {f : σ → MvPowerSeries σ ℂ} :
    Unipotent f → (∀ i, Adm K (f i)) → ∀ i, Adm K (revert f i)

namespace Adm

variable [AdmKit] {K : Amb} [NumberField K]
variable {σ τ : Type} [Finite σ] [Finite τ] {f g : MvPowerSeries σ ℂ}

protected lemma C {c : ℂ} (hc : c ∈ K) : Adm K (C c : MvPowerSeries σ ℂ) :=
  AdmKit.C hc

protected lemma X (i : σ) : Adm K (X i) :=
  AdmKit.X i

lemma zero : Adm K (0 : MvPowerSeries σ ℂ) := by
  simpa using Adm.C (σ := σ) (K.zero_mem)

lemma one : Adm K (1 : MvPowerSeries σ ℂ) := by
  simpa using Adm.C (σ := σ) (K.one_mem)

lemma add (hf : Adm K f) (hg : Adm K g) : Adm K (f + g) := AdmKit.add hf hg
lemma mul (hf : Adm K f) (hg : Adm K g) : Adm K (f * g) := AdmKit.mul hf hg

lemma neg (hf : Adm K f) : Adm K (-f) := by
  simpa using (Adm.C (K.neg_mem K.one_mem)).mul hf

lemma inverse (hf : Adm K f) : Adm K (Ring.inverse f) := AdmKit.inverse hf

lemma subst (hf : Adm K f) {a : σ → MvPowerSeries τ ℂ}
    (ha : HasSubst a) (hadm : ∀ i, Adm K (a i)) : Adm K (subst a f) :=
  AdmKit.subst hf ha hadm

lemma rename (hf : Adm K f) (a : σ → τ) : Adm K (rename a f) := by
  rw [rename_eq_subst]
  exact hf.subst (.X_comp _) (fun _ => Adm.X _)

omit [AdmKit] [Finite σ] in
lemma _root_.SAV.series_inv_eq (f : MvPowerSeries σ ℂ) :
    f⁻¹ = Ring.inverse f := by
  by_cases h : IsUnit f
  · apply h.mul_left_cancel
    rw [Ring.mul_inverse_cancel _ h, MvPowerSeries.mul_inv_cancel _ ((Aug.isUnit_iff f).mp h)]
  · rw [Ring.inverse_non_unit _ h]
    apply MvPowerSeries.inv_eq_zero.mpr
    exact not_ne_iff.mp (mt (Aug.isUnit_iff f).mpr h)

lemma inv (hf : Adm K f) : Adm K f⁻¹ := by
  rw [series_inv_eq]
  exact hf.inverse

variable (K σ) in
@[expose] def ring : Subring (MvPowerSeries σ ℂ) where
  carrier := {f | Adm K f}
  add_mem' := add
  zero_mem' := zero
  neg_mem' := neg
  mul_mem' := mul
  one_mem' := one

lemma sub (hf : Adm K f) (hg : Adm K g) : Adm K (f - g) :=
  (ring K σ).sub_mem hf hg

lemma pow (hf : Adm K f) (n : ℕ) : Adm K (f ^ n) :=
  (ring K σ).pow_mem hf n

lemma smul (hf : Adm K f) {c : ℂ} (hc : c ∈ K) : Adm K (c • f) := by
  rw [Algebra.smul_def, MvPowerSeries.algebraMap_apply]
  simpa using (Adm.C hc).mul hf

variable {ι : Type*}

lemma sum {s : Finset ι} {f : ι → MvPowerSeries σ ℂ}
    (hf : ∀ i ∈ s, Adm K (f i)) :
    Adm K (∑ i ∈ s, f i) :=
  (ring K σ).sum_mem hf

lemma prod {s : Finset ι} {f : ι → MvPowerSeries σ ℂ}
    (hf : ∀ i ∈ s, Adm K (f i)) :
    Adm K (∏ i ∈ s, f i) :=
  (ring K σ).prod_mem hf

end Adm

end SAV
