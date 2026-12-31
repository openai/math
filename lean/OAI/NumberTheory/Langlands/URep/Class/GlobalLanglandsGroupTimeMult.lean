module

public import OAI.NumberTheory.Langlands.URep.Class.TimeGroupTimeMult
public import OAI.NumberTheory.Langlands.URep.Class.UOpsDefs
public import OAI.NumberTheory.Langlands.URep.Class.Invariants
import OAI.NumberTheory.Langlands.UnitaryDualUnit
import OAI.NumberTheory.Langlands.FRep.FRepHom

/-! Time multiplicity for representations trivial on the time section. -/

public section

namespace OAI.NumberTheory.Langlands.URep.Class

open Analysis.Langlands

variable {K : Type*} [Group K] [TopologicalSpace K]

theorem timeMult_at_zero (X : Class (TimeGroup K)) :
    X.timeMult 0 = homDim 1 X := by
  rw [timeMult, show (timeChar 0 |>.comp (.fst _ K)).toMonoidHom = 1 from
    MonoidHom.ext fun z ↦ timeChar_zero_apply z.1, FRep.line_one]
  exact (rep_one.symm.trans (rep_iso 1)).homDim X.rep_iso

theorem timeMult_eq_zero_of_const {X : Class (TimeGroup K)}
    {R : FRep ℂ (TimeGroup K)} (h : X.rep.Iso R)
    (hc : ∀ s, R.ρ (s,1) = 1) {t : ℝ} (ht : t ≠ 0) :
    X.timeMult t = 0 := by
  have : ∃ s, timeChar t s ≠ 1 := by
    by_contra! e
    exact ht (timeChar_injective (DFunLike.ext _ _ (fun s ↦ by simp [e])))
  obtain ⟨s,hs⟩ := this
  rw [timeMult, (FRep.Iso.refl _).homDim h, FRep.homDim_eq_zero]
  intro f
  apply DFunLike.ext
  intro x
  have hh := f.comm (s,1) x
  rw [hc] at hh
  change f (timeChar t s • x) = f x at hh
  rw [map_smul] at hh
  have : (timeChar t s - 1) • f x = 0 := by rw [sub_smul, one_smul, sub_eq_zero]; exact hh
  exact (smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hs)

end OAI.NumberTheory.Langlands.URep.Class
