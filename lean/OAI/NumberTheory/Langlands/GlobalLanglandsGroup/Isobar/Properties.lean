module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Ops
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.IsobarCorr
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Weak

import OAI.NumberTheory.Langlands.URep.Class.Terms
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.UOpsRoots
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Window

/-! Isobar multiplicities, duality, Satake and uniqueness. -/

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

variable [HasCoeff K]

namespace Isobar

open _root_.Filter

section

variable [Corr K]

@[simp] theorem simple_coeff (I : Isobar F) : (I.coeff K ι).Simple ↔ I.Cuspidal :=
  I.simple_coeff_iff K ι

theorem mult_eq_homDim (I : Isobar F) (p : TotalCusp F) :
    I.mult p = (_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.coeff K ι p.cusp).homDim (I.coeff K ι) := by
  classical
  induction I using Multiset.induction with
  | empty => simp
  | cons q I ih =>
    rw [← Multiset.singleton_add, mult_add, coeff_add, coeff_singleton,
      URep.Class.homDim_add_right, ih, mult_singleton]
    congr 1
    change _ = (Corr.label K ι q).val.mult (Corr.label K ι p)
    rw [URep.Class.mult_val]
    exact if_congr (Corr.bijective_label K ι).1.eq_iff.symm rfl rfl

theorem pairing_eq (I J : Isobar F) :
    I.pairing J = (I.coeff K ι).homDim (J.coeff K ι) := by
  induction I using Multiset.induction with
  | empty => simp
  | cons p I ih =>
    rw [← Multiset.singleton_add, pairing_add, ih, pairing_singleton, coeff_add,
      coeff_singleton, URep.Class.homDim_add_left, mult_eq_homDim K ι]

end

variable [Stabilizers K] [WeakCorr K]

@[simp] theorem coeff_dual (I : Isobar F) :
    I.dual.coeff K ι = (I.coeff K ι).dual := by
  induction I using Multiset.induction with
  | empty => simp
  | cons p I ih =>
    rw [dual_cons, coeff_cons, coeff_cons, ih, URep.Class.dual_add,
      ← WeakCorr.dual]
    rfl

theorem roots_coeff (I : Isobar F) :
    ∀ᶠ v in cofinite, ∀ f ∈ frobs K ι v, (I.coeff K ι).roots f⁻¹ = I.satake v := by
  induction I using Multiset.induction with
  | empty => simp
  | cons p I ih =>
    filter_upwards [WeakCorr.satake K ι p.cusp, ih] with v h hv f hf
    rw [coeff_cons, URep.Class.roots_add, h f hf, hv f hf, satake_cons]

variable [Corr K] [PrimeDistribution K]

include K ι

theorem unique (I J : Isobar F)
    (h : ∀ᶠ v in degreeOne F, (I.satake v).sum = (J.satake v).sum) :
    I = J := by
  apply (coeff_inj K ι).mp
  apply urep_eq_of_frobs_inv
  filter_upwards [degreeOne_le_cofinite (I.roots_coeff K ι),
    degreeOne_le_cofinite (J.roots_coeff K ι), h] with v hI hJ hv f hf
  rw [← URep.Class.sum_roots, ← URep.Class.sum_roots, hI f hf, hJ f hf, hv]

theorem independent {J : Type*} [Fintype J] (p : J → TotalCusp F) (hp : Function.Injective p)
    (c : J → ℂ) (h : ∀ᶠ v in degreeOne F, ∑ j, c j * ((p j).cusp.satake v).sum = 0) :
    ∀ j, c j = 0 := by
  apply independent_frobs_inv (fun j ↦ Corr.label K ι (p j))
    ((Corr.bijective_label K ι).1.comp hp)
  have he := eventually_all.mpr (fun j ↦ WeakCorr.satake K ι (p j).cusp)
  filter_upwards [h, degreeOne_le_cofinite he] with v hv hm f hf
  refine Eq.trans (Finset.sum_congr rfl (fun j _ ↦ ?_)) hv
  rw [← hm j f hf, URep.Class.sum_roots]
  rfl

/-- P6 fun:independence (simultaneous version). -/
theorem linearIndependent {S : Set (FinPlace F)} (hS : S ∈ degreeOne F) :
    LinearIndependent ℂ (fun p : TotalCusp F ↦ fun v : S ↦ (p.cusp.satake v).sum) := by
  rw [linearIndependent_iff']
  intro s g h i hi
  refine independent K ι (fun p : s ↦ p.val) Subtype.val_injective (fun p ↦ g p) ?_ ⟨i,hi⟩
  filter_upwards [hS] with v hv
  have e := congrFun h ⟨v,hv⟩
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at e
  exact (s.sum_attach _).trans e

end Isobar
end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
