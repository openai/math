module

public import OAI.NumberTheory.ShaAV.MX.Path.Arc
public import OAI.NumberTheory.ShaAV.Inf.Action

/-!
# Rationality under change of variables
-/

public section

open Filter OAI.NumberTheory.ShaFiniteness MvPowerSeries

namespace SAV.PV.Inf

variable {σ τ : Type*} {K : Amb} {X : PV} {p : X.Arc σ}

lemma coeff_subst_mem {a : σ → MvPowerSeries τ ℂ} (ha : HasSubst a)
    (ham : ∀ i d, coeff d (a i) ∈ K) {f : MvPowerSeries σ ℂ}
    (hf : ∀ d, coeff d f ∈ K) :
    ∀ d, coeff d (f.subst a) ∈ K := by
  refine coeff_mem_iff_fixed.mpr fun g hg => ?_
  rw [map_subst ha, coeff_mem_iff_fixed.mp hf g hg,
    funext (fun i => coeff_mem_iff_fixed.mp (ham i) g hg)]

lemma Rat.subst (hp : p.Rat K) {a : σ → MvPowerSeries τ ℂ} (ha : HasSubst a)
    (ham : ∀ i d, coeff d (a i) ∈ K) :
    (p.subst a).Rat K := by
  intro i
  rw [subst_coord _ ha]
  exact coeff_subst_mem ha ham (hp i)

lemma Rat.rename (hp : p.Rat K) (f : σ → τ) [TendstoCofinite f] :
    (p.rename f).Rat K := by
  classical
  rw [rename_eq_subst]
  apply hp.subst (.X_comp _)
  intro i d
  rw [Function.comp_apply, coeff_X]
  split <;> simp

end SAV.PV.Inf
