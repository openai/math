module

public import OAI.NumberTheory.ShaAV.Inf.Standard
public import OAI.NumberTheory.ShaAV.Inf.ActGroup

/-!
# The standard factors on conjugate arcs
-/

@[expose] public section
noncomputable section

namespace SAV.PV.Inf

open OAI.NumberTheory.ShaFiniteness

variable {σ : Type*} {X : AV} {K : Amb} {g : AutC}

@[simp] lemma constantCoeff_normer (p : X.Arc σ) (n : ℤ) :
    (p.normer n).constantCoeff = X.normer n p.base :=
  p.res_normer n

@[simp] lemma constantCoeff_para (p q : X.Arc σ) :
    (p.para q).constantCoeff = X.para p.base q.base :=
  p.res_para q

lemma act_factor {A B : PV} (ha : A.Stable g) (hb : B.Stable g)
    {φ φ' : A → B} (hφ : ∀ x, φ' (A.act g x) = B.act g (φ x))
    {f f' : A → ℂ} (hf : ∀ x, f' (A.act g x) = g (f x)) (d : ℕ) (p : A.Arc σ) :
    (p.act g).factor B φ' d f' =
      MvPowerSeries.map (g : ℂ →+* ℂ) (p.factor B φ d f) := by
  unfold factor
  rw [act_base _ ha, hφ, hb.lead_act]
  exact p.act_form ha (fun x => by simp [hf, var, hφ, hb.coord_act]) _

variable [X.Standard]

lemma act_normer (hg : X.Stable g) (p : X.Arc σ) (n : ℤ) :
    (p.act g).normer n = MvPowerSeries.map (g : ℂ →+* ℂ) (p.normer n) := by
  unfold normer
  exact act_factor hg.toStable hg.toStable (fun x => (hg.act_zsmul n x).symm)
    (hg.normer_act n) _ p

lemma act_para (hg : X.Stable g) (p q : X.Arc σ) :
    (p.act g).para (q.act g) = MvPowerSeries.map (g : ℂ →+* ℂ) (p.para q) := by
  unfold para
  rw [← pair_act hg.toStable hg.toStable]
  apply act_factor (hg.prod hg.toStable) (hg.prod hg.toStable)
  · intro z
    rw [hg.act_prod hg.toStable, hg.act_prod hg.toStable, hg.act_add, hg.act_sub]
  · intro z
    rw [hg.act_prod hg.toStable]
    exact hg.para_act _ _

variable {p q : X.Arc σ}

lemma Rat.normer (hp : p.Rat K) (h : X.Defined K) (n : ℤ) :
    ∀ d, MvPowerSeries.coeff d (p.normer n) ∈ K :=
  coeff_mem_iff_fixed.mpr fun _ hg => by rw [← act_normer (h hg), hp.act hg]

lemma Rat.para (hp : p.Rat K) (hq : q.Rat K) (h : X.Defined K) :
    ∀ d, MvPowerSeries.coeff d (p.para q) ∈ K :=
  coeff_mem_iff_fixed.mpr fun _ hg => by rw [← act_para (h hg), hp.act hg, hq.act hg]

end SAV.PV.Inf
