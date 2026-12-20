module

public import OAI.NumberTheory.ShaAV.MX.Path.Arc
public import OAI.NumberTheory.ShaAV.Inf.Group

/-!
# Reparametrization of sums of arcs
-/

public section

open Filter MvPowerSeries

namespace SAV.PV.Inf

variable {σ τ : Type*} {a : σ → MvPowerSeries τ ℂ}
variable (f : σ → τ) [TendstoCofinite f]

section
variable {X : PV} (p : X.Arc σ) (g : X → ℂ)

lemma subst_eval (ha : HasSubst a) :
    (p.subst a).eval g = (p.eval g).subst a := by
  rw [subst_eq_map _ ha, map_eval, substAlgHom_apply]

lemma subst_form (ha : HasSubst a) (d : ℕ) :
    (p.subst a).form d g = (p.form d g).subst a := by
  rw [subst_eq_map _ ha, map_form, substAlgHom_apply]

lemma rename_eval : (p.rename f).eval g = (p.eval g).rename f :=
  map_eval ..

lemma rename_form (d : ℕ) : (p.rename f).form d g = (p.form d g).rename f :=
  map_form ..

end

variable {X : AV} (p q : X.Arc σ) (a : σ → MvPowerSeries τ ℂ)

lemma zero_subst : (0 : X.Arc σ).subst a = 0 :=
  zero_map (substHom a)

lemma add_subst :
    (p + q).subst a = p.subst a + q.subst a :=
  add_map p q (substHom a)

lemma neg_subst : (-p).subst a = -(p.subst a) :=
  neg_map p (substHom a)

lemma sub_subst :
    (p - q).subst a = p.subst a - q.subst a :=
  sub_map p q (substHom a)

lemma nsmul_subst (n : ℕ) :
    (n • p).subst a = n • p.subst a :=
  nsmul_map n p (substHom a)

lemma sum_subst {ι : Type*} (s : Finset ι) (p : ι → X.Arc σ) :
    (∑ i ∈ s, p i).subst a = ∑ i ∈ s, (p i).subst a :=
  map_sum (X.infMap (substHom a)) p s

lemma zero_rename : (0 : X.Arc σ).rename f = 0 :=
  zero_map (MvPowerSeries.rename f)

lemma add_rename :
    (p + q).rename f = p.rename f + q.rename f :=
  add_map p q (MvPowerSeries.rename f)

lemma neg_rename : (-p).rename f = -(p.rename f) :=
  neg_map p (MvPowerSeries.rename f)

lemma sub_rename :
    (p - q).rename f = p.rename f - q.rename f :=
  sub_map p q (MvPowerSeries.rename f)

lemma nsmul_rename (n : ℕ) :
    (n • p).rename f = n • p.rename f :=
  nsmul_map n p (MvPowerSeries.rename f)

lemma sum_rename {ι : Type*} (s : Finset ι) (p : ι → X.Arc σ) :
    (∑ i ∈ s, p i).rename f = ∑ i ∈ s, (p i).rename f :=
  map_sum (X.infMap (MvPowerSeries.rename f)) p s

end SAV.PV.Inf
