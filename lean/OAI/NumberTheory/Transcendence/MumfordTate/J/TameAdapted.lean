module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.GeoSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.J.Cochar

/-!
# Transported cocharacter data

For use in Paper 1 §J. These data are as in the period algorithm answers (`muAnswer`),
but additionally include an algebraic point in the torsor transporting the
cocharacter to one splitting the de Rham Hodge filtration.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Groups Matrix Effective

variable {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]

/-- The cocharacter is conjugate within Mumford–Tate to the first Hodge cocharacter. -/
def IsMu (X : Sys K n) (μ : Cochar n qbar) : Prop :=
  ∃ g ∈ X.mt RI.hod, ∀ t, X.T (.hod (t, 1)) = g * (μ.base ℂ).hom t * g⁻¹

structure Adapted (X : Sys K n) (μ : Cochar n qbar) (z : GL n qbar) : Prop where
  isMu : IsMu X μ
  torsor : X.P⁻¹ * GeneralLinearGroup.map (algebraMap qbar ℂ) z ∈ X.mt RI.hod
  fil (i : ℤ) (v : n → ℂ) :
    v ∈ X.FdR RI.hod i ↔
      ∀ j, μ.1 j < i →
        (GeneralLinearGroup.map (algebraMap qbar ℂ) (z * μ.2)⁻¹).val.mulVec v j = 0

def adaptedData : SysData :=
  fun _ _ n _ _ _ X => FIND a : Cochar n qbar × GL n qbar, Adapted X a.1 a.2

def AdaptedAlgorithm (geo : GeoPred) : Prop :=
  SysReduction (sysPeriodData geo) adaptedData

theorem IsMu.mem_mt {X : Sys K n} {μ : Cochar n qbar}
    (h : IsMu X μ) (t : ℂˣ) : (μ.base ℂ).hom t ∈ X.mt RI.hod := by
  obtain ⟨g, hg, he⟩ := h
  have := (X.mt RI.hod).mul_mem ((X.mt RI.hod).inv_mem hg)
    ((X.mt RI.hod).mul_mem (X.T_mem_mt RI.hod (t, 1)) hg)
  rwa [he, inv_mul_cancel_right, inv_mul_cancel_left] at this

end OAI.NumberTheory.Transcendence.MumfordTate.J
