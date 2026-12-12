module

public import OAI.NumberTheory.Transcendence.PeriodSystems.FramedSystems
public import OAI.NumberTheory.Transcendence.IteratedPeriods.PrimitivePeriodFamilies
import OAI.NumberTheory.Transcendence.IteratedPeriods.PresentationOperations
import OAI.NumberTheory.Transcendence.Groups.RSys.Hom

/-! # Local presentations of framed period systems -/

public section

namespace OAI.NumberTheory.Transcendence.PeriodSystems.FramedPeriodSystem

open IteratedPeriods Groups Matrix

variable {V W : MarkedBase} {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

/-- Every designated de Rham frame has a local presentation in the given period-system recipe. -/
structure HasLocalPresentations (F : FramedPeriodSystem W n) (R : SystemRecipe) : Prop where
  presentation {K : IntermediateField ℚ ℂ} {P : AffineProbe W K} {X : P.Frame n} :
    F.IsFrame X → LocalPeriodPresentation (primitivePeriodFamilies R) P.eval X

namespace HasLocalPresentations

theorem tate (W : MarkedBase) (R : SystemRecipe) : (FramedPeriodSystem.tate W).HasLocalPresentations R where
  presentation := by rintro _ _ _ rfl; exact .tate _

theorem unit (W : MarkedBase) (R : SystemRecipe) : (FramedPeriodSystem.unit W).HasLocalPresentations R where
  presentation := by rintro _ _ _ rfl; exact .unit _

theorem zero (W : MarkedBase) (R : SystemRecipe) : (FramedPeriodSystem.zero W).HasLocalPresentations R where
  presentation := by
    rintro _ _ _ rfl
    exact .sub (.unit _) (b := 0) (d := 0)
      (fun _ => ⟨RSys.isHom_zero _ _, Subsingleton.elim ..⟩)
      (fun _ _ _ => Subsingleton.elim ..) ⟨0, Subsingleton.elim ..⟩

variable {R : SystemRecipe} {F : FramedPeriodSystem W n} {G : FramedPeriodSystem W m}

theorem sum (h : F.HasLocalPresentations R) (k : G.HasLocalPresentations R) :
    (F.sum G).HasLocalPresentations R where
  presentation := by
    rintro _ _ _ ⟨_, _, hx, hy, rfl⟩
    exact (h.presentation hx).sum (k.presentation hy)

theorem tensor (h : F.HasLocalPresentations R) (k : G.HasLocalPresentations R) :
    (F.tensor G).HasLocalPresentations R where
  presentation := by
    rintro _ _ _ ⟨_, _, hx, hy, rfl⟩
    exact (h.presentation hx).tens (k.presentation hy)

theorem dual (h : F.HasLocalPresentations R) : F.dual.HasLocalPresentations R where
  presentation := by
    rintro _ _ _ ⟨_, hx, rfl⟩
    exact (h.presentation hx).dual

theorem reindex (h : F.HasLocalPresentations R) (e : n ≃ m) :
    (F.reindex e).HasLocalPresentations R where
  presentation := by
    rintro _ _ _ ⟨_, hx, rfl⟩
    exact (h.presentation hx).reindex e

theorem pull (h : F.HasLocalPresentations R) (j : MarkedBaseMap V W) :
    (F.pull j).HasLocalPresentations R where
  presentation := by
    rintro _ P _ ⟨_, hx, rfl⟩
    exact (h.presentation hx).restrict (P.continuous_mapPush j)

end HasLocalPresentations

end OAI.NumberTheory.Transcendence.PeriodSystems.FramedPeriodSystem
