module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Coeff
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CoeffCorr

import OAI.NumberTheory.Langlands.URep.Class.Terms
import OAI.NumberTheory.Langlands.UnitaryDualUnit
import OAI.NumberTheory.Langlands.UOpsOps

/-! The isobar coefficient bijection. -/

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

variable [HasCoeff K] [Corr K]

namespace Corr

def label (p : TotalCusp F) : UDual (ZF K ι) :=
  ⟨coeff K ι p.cusp, simple K ι p.cusp⟩

@[simp] lemma val_label (p : TotalCusp F) : (label K ι p).val = coeff K ι p.cusp := rfl

@[simp] lemma dim_label (p : TotalCusp F) : (label K ι p).dim = p.rank := dim K ι p.cusp

theorem bijective_label : Function.Bijective (label K ι) := by
  constructor
  · intro p q h
    have hr : p.rank = q.rank := by simpa using congrArg UDual.dim h
    rcases p with ⟨n, hn, π⟩
    rcases q with ⟨m, hm, τ⟩
    change n = m at hr
    subst m
    have : NeZero n := ⟨hn⟩
    have : π = τ := injective K ι (congrArg UDual.val h)
    cases this
    rfl
  · intro u
    have : NeZero u.val.dim := ⟨(URep.Class.dim_pos_of_simple u.2).ne'⟩
    obtain ⟨π, h⟩ := surjective K ι u.val u.2 rfl
    exact ⟨.of π, UDual.ext h⟩

end Corr

namespace Isobar

@[simp] theorem dim_coeff (I : Isobar F) : (I.coeff K ι).dim = I.rank := by
  induction I using Multiset.induction with
  | empty => simp
  | cons p I ih => simp [Corr.dim, ih]

theorem bijective_coeff : Function.Bijective (coeff K ι) := by
  let e := Equiv.ofBijective (Corr.label K ι) (Corr.bijective_label K ι)
  let e' : Isobar F ≃ Multiset (UDual (ZF K ι)) :=
    { toFun := Multiset.map e
      invFun := Multiset.map e.symm
      left_inv := fun I => by simp
      right_inv := fun J => by simp }
  have h : coeff K ι = URep.Class.total _ ∘ e' := by
    funext I
    simp only [Function.comp_apply, e', Equiv.coe_fn_mk, URep.Class.total_apply,
      Multiset.map_map]
    rfl
  rw [h]
  exact URep.Class.total_bijective.comp e'.bijective

@[simp] theorem coeff_inj {I J : Isobar F} : I.coeff K ι = J.coeff K ι ↔ I = J :=
  (bijective_coeff K ι).1.eq_iff

theorem simple_coeff_iff (I : Isobar F) : (I.coeff K ι).Simple ↔ ∃ p, I = {p} := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := (Corr.bijective_label K ι).2 ⟨_, h⟩
    refine ⟨p, (coeff_inj K ι).mp ?_⟩
    rw [coeff_singleton]
    exact congrArg UDual.val hp.symm
  · rintro ⟨p, rfl⟩
    rw [coeff_singleton]
    exact Corr.simple ..

end Isobar

variable (x y : URep.Class (ZF K ι)) (I : Isobar F)

@[simp] theorem coeff_isobar : (isobar K ι x).coeff K ι = x :=
  coeff_isobar_of_exists _ _ _ ((Isobar.bijective_coeff K ι).2 x)

@[simp] theorem isobar_coeff : isobar K ι (I.coeff K ι) = I :=
  (Isobar.coeff_inj K ι).mp (coeff_isobar _ _ _)

/-- The isobar coefficient equivalence under full correspondence. -/
def coeffEquiv : Isobar F ≃+ URep.Class (ZF K ι) :=
  ⟨⟨_, _, isobar_coeff K ι, coeff_isobar K ι⟩, Isobar.coeff_add K ι⟩

@[simp] theorem coeffEquiv_apply : coeffEquiv K ι I = I.coeff K ι := rfl

@[simp] theorem coeffEquiv_symm_apply : (coeffEquiv K ι).symm x = isobar K ι x := rfl

@[simp] theorem rank_isobar : (isobar K ι x).rank = x.dim := by
  rw [← Isobar.dim_coeff K ι, coeff_isobar]

@[simp] theorem isobar_zero : isobar K ι 0 = 0 := map_zero (coeffEquiv K ι).symm

@[simp] theorem isobar_add : isobar K ι (x + y) = isobar K ι x + isobar K ι y :=
  map_add (coeffEquiv K ι).symm _ _

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
