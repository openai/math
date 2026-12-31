module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Reeds.Short
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Reeds.Cut
public import OAI.NumberTheory.Langlands.BridgeDefs
public import OAI.NumberTheory.Langlands.UnitaryDefs
import OAI.NumberTheory.Langlands.ParamBridge
import OAI.NumberTheory.Langlands.BridgeFactors
import OAI.NumberTheory.Langlands.Param.Detector
import OAI.NumberTheory.Langlands.WD.FssBasic
import OAI.NumberTheory.Langlands.FRep.UnitaryCriterion

/-! # Trace tests and cuts -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Reeds

open WeilDegree

variable {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]

/-- Center zero of all strings: bounded multiplicity spaces U_{h+1}. -/
def CenterZero (D : WD ℂ W) : Prop :=
  ∀ h : ℕ, let X := (D.toParam.multSp h).rep
           ∀ (x : X) (f : X →ₗ[ℂ] ℂ), ∃ C : ℝ, ∀ g, ‖f (X.ρ g x)‖ ≤ C

theorem centerZero_iff (D : WD ℂ W) : CenterZero D ↔ D.toParam.Unitary := by
  rw [Param.unitary_iff_multSp, CenterZero]
  apply forall_congr'
  intro
  rw [Param.Unitary, FRep.UNITARY_iff, and_iff_right (Param.isContinuous_rep _)]

/-- Short positive (geometric) tests suffice (lem:strings-trace).
Covers asks that every simultaneous pair of inertia images occurs on R. -/
theorem trace_test (D E : WD ℂ W) (sd : D.Fss) (se : E.Fss)
    (cd : CenterZero D) (ce : CenterZero E)
    (hd : D.r.dim = E.r.dim) {Φ : W} (hΦ : deg Φ = -1)
    {R : Set W} (hr : Covers D E R) (test : ShortTest D E Φ R) :
    D.Iso E := by
  rw [centerZero_iff] at cd ce
  rw [← sd.fss_eq, ← se.fss_eq]
  rw [← WD.toParam_eq_iff]
  apply cd.eq_of_weilPart ce
  rw [D.weilPart_toParam, E.weilPart_toParam]
  exact Param.ext (char_of_shortTest D E hd hΦ hr test)

/-- Kernel dimension and trace recovery (lem:strings-kernel). Lengths h+1 and j+1. -/
theorem kernel (D : WD ℂ W) (A : FRep ℂ W) (hA : A.OpenKer) (ha : 0 < A.dim) (j : ℕ) :
    let C := D.tensor (WD.centered A hA j)
    C.ker.dim =
      A.dim * ∑ h ∈ Finset.range D.r.dim, (D.toParam.multSp h).dim * min (h+1) (j+1) ∧
    C.ker.dim ≤ A.dim * D.r.dim ∧
    (C.ker.dim = A.dim * D.r.dim ↔ Stretched D.toParam j) ∧
    (Stretched D.toParam j →
      ∀ g : W, C.ker.char g = recovery (q W) j (-deg g) * C.r.char g) := by
  intro C
  let B := A.toParam hA.isContinuous
  have hc : C.toParam = D.toParam * B.sp j := by
    simp only [C, WD.toParam_tensor, WD.toParam_centered, B]
  have hb : B.dim = A.dim := A.dim_toParam _
  rw [← FRep.dim_toParam C.openKer_ker.isContinuous, ← C.kerPart_toParam, hc,
      ← hb, ← D.dim_toParam]
  refine ⟨dim_kernel .., dim_kernel_le .., stretch_iff _ _ _ (hb ▸ ha), fun h g => ?_⟩
  have t := trace_kernel D.toParam B j h g
  rw [← hc, C.kerPart_toParam, C.weilPart_toParam] at t
  exact t

end OAI.NumberTheory.Langlands.GaloisReciprocity.Reeds
