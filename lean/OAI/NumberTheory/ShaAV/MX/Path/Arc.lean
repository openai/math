module

public import OAI.NumberTheory.ShaAV.Inf.Arc
public import Mathlib.RingTheory.MvPowerSeries.Rename

/-!
# Substitutions in formal arcs
-/

@[expose] public section
noncomputable section

open Filter MvPowerSeries

namespace SAV.PV.Inf

variable {σ τ υ : Type*} {X : PV} (p : X.Arc σ)

open Classical in
/-- Homomorphism used in arc substitution. If not substitutable, we fall
back to substituting zero. -/
def substHom (a : σ → MvPowerSeries τ ℂ) :
    MvPowerSeries σ ℂ →ₐ[ℂ] MvPowerSeries τ ℂ :=
  if h : HasSubst a then substAlgHom h else substAlgHom .zero

/-- Composition of a formal arc with a change of variables. -/
def subst (a : σ → MvPowerSeries τ ℂ) : X.Arc τ :=
  p.map (substHom a)

@[simp] lemma subst_base (a : σ → MvPowerSeries τ ℂ) :
    (p.subst a).base = p.base := rfl

@[simp] lemma subst_lift (x : X) (a : σ → MvPowerSeries τ ℂ) :
    (X.lift x).subst a = X.lift x :=
  lift_map _ _

variable {a : σ → MvPowerSeries τ ℂ}

lemma subst_eq_map (ha : HasSubst a) :
    p.subst a = p.map (substAlgHom ha) := by
  simp [subst, substHom, ha]

lemma subst_coord (ha : HasSubst a) (i : X.ι) :
    (p.subst a).coord i = (p.coord i).subst a := by
  rw [subst_eq_map _ ha, map_coord, substAlgHom_apply]

lemma subst_aff (ha : HasSubst a) (i j : X.ι) :
    (p.subst a).aff i j = (p.aff i j).subst a := by
  rw [subst_eq_map _ ha, map_aff, substAlgHom_apply]

lemma subst_subst (ha : HasSubst a)
    {b : τ → MvPowerSeries υ ℂ} (hb : HasSubst b) :
    (p.subst a).subst b = p.subst (fun i => (a i).subst b) := by
  have h : HasSubst (fun i => (a i).subst b) := by
    simpa using ha.comp hb
  refine ext fun i => ?_
  rw [subst_coord _ hb, subst_coord _ ha, subst_coord _ h, subst_comp_subst_apply ha hb]

@[simp] lemma subst_X : p.subst MvPowerSeries.X = p := by
  refine ext fun i => ?_
  rw [subst_coord _ .X, subst_self]
  rfl

@[simp] lemma subst_zero :
    (p.subst 0 : X.Arc τ) = X.lift p.base := by
  refine ext fun i => ?_
  have h : HasSubst (0 : σ → MvPowerSeries τ ℂ) := HasSubst.zero
  rw [subst_coord _ h, subst_zero_eq_C_constantCoeff]
  simp [algebraMap_apply]

variable (f : σ → τ) (g : τ → υ) [TendstoCofinite f] [TendstoCofinite g]

def rename : X.Arc τ :=
  p.map (MvPowerSeries.rename f)

@[simp] lemma rename_base : (p.rename f).base = p.base := rfl

@[simp] lemma rename_lift (x : X) : (X.lift x).rename f = X.lift x :=
  lift_map _ _

@[simp] lemma rename_coord (i : X.ι) :
    (p.rename f).coord i = MvPowerSeries.rename f (p.coord i) := rfl

@[simp] lemma rename_aff (i j : X.ι) :
    (p.rename f).aff i j = MvPowerSeries.rename f (p.aff i j) :=
  map_aff ..

lemma rename_rename : (p.rename f).rename g = p.rename (g ∘ f) :=
  ext fun i => MvPowerSeries.rename_rename f g (p.coord i)

lemma rename_eq_subst : p.rename f = p.subst (MvPowerSeries.X ∘ f) := by
  refine ext fun i => ?_
  rw [rename_coord, subst_coord _ (.X_comp _), MvPowerSeries.rename_eq_subst]

lemma subst_rename {b : τ → MvPowerSeries υ ℂ} (hb : HasSubst b) :
    (p.rename f).subst b = p.subst (b ∘ f) := by
  rw [rename_eq_subst, subst_subst _ (.X_comp _) hb]
  simp only [Function.comp_apply, MvPowerSeries.subst_X hb]
  rfl

lemma rename_subst (ha : HasSubst a) :
    (p.subst a).rename g = p.subst (fun i => MvPowerSeries.rename g (a i)) := by
  simp only [rename_eq_subst, MvPowerSeries.rename_eq_subst]
  exact subst_subst _ ha (.X_comp _)

end SAV.PV.Inf
