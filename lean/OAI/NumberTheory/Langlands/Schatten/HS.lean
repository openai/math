module

public import OAI.NumberTheory.Langlands.UnitBesselFamilies
public import OAI.NumberTheory.Langlands.StrongerNorm

/-! # The Hilbert–Schmidt norm and space of Hilbert–Schmidt operators -/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace OAI.NumberTheory.Langlands.Schatten

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

variable {T : E →L[𝕜] F} {ι : Type*} {x : ι → E}

theorem eHsNorm_sq_le_iff {b : ℝ≥0∞} :
    eHsNorm T ^ 2 ≤ b ↔
      ∀ (n : ℕ) (x : Fin n → E), Bessel 𝕜 x → ∑ i, ‖T (x i)‖ₑ ^ 2 ≤ b := by
  simp_rw [eHsNorm, ENNReal.iSup_pow_of_ne_zero (show 2 ≠ 0 by decide),
    enorm_sq_pi, iSup_le_iff]

theorem Bessel.sum_le_eHsNorm (hx : Bessel 𝕜 x) (s : Finset ι) (T : E →L[𝕜] F) :
    ∑ i ∈ s, ‖T (x i)‖ₑ ^ 2 ≤ eHsNorm T ^ 2 := by
  rw [← s.sum_attach, Finset.attach_eq_univ, ← (Fintype.equivFin s).symm.sum_comp]
  exact eHsNorm_sq_le_iff.mp le_rfl _ _
    (hx.comp (Subtype.val_injective.comp (Fintype.equivFin s).symm.injective))

theorem Bessel.tsum_le_eHsNorm (hx : Bessel 𝕜 x) (T : E →L[𝕜] F) :
    ∑' i, ‖T (x i)‖ₑ ^ 2 ≤ eHsNorm T ^ 2 := by
  rw [ENNReal.tsum_eq_iSup_sum]
  exact iSup_le fun s => hx.sum_le_eHsNorm s _

theorem Bessel.le_eHsNorm [Fintype ι] (hx : Bessel 𝕜 x) (T : E →L[𝕜] F) :
    ‖WithLp.toLp 2 (fun i => T (x i))‖ₑ ≤ eHsNorm T := by
  rw [← ennreal_sq_le_sq, enorm_sq_pi]
  exact hx.sum_le_eHsNorm Finset.univ _

theorem enorm_le_eHsNorm (T : E →L[𝕜] F) : ‖T‖ₑ ≤ eHsNorm T := by
  refine enorm_op_le fun x hx => ennreal_sq_le_sq.mp ?_
  simpa using (bessel_one 𝕜 hx).sum_le_eHsNorm Finset.univ T

theorem eHsNorm_add_le (S T : E →L[𝕜] F) :
    eHsNorm (S + T) ≤ eHsNorm S + eHsNorm T := by
  rw [eHsNorm_def]
  refine iSup_le fun n => iSup_le fun x => iSup_le fun hx => ?_
  exact (enorm_add_le _ _).trans (add_le_add (hx.le_eHsNorm S) (hx.le_eHsNorm T))

theorem eHsNorm_smul (a : 𝕜) (T : E →L[𝕜] F) :
    eHsNorm (a • T) = ‖a‖ₑ * eHsNorm T := by
  simp_rw [eHsNorm, ENNReal.mul_iSup]
  refine iSup_congr fun n => iSup_congr fun x => iSup_congr fun _ => ?_
  exact enorm_smul a (WithLp.toLp 2 (fun i => T (x i)))

/-- Lower semicontinuity for pointwise convergence. -/
theorem lowerSemicontinuous_eHsNorm {X : Type*} [TopologicalSpace X] {f : X → E →L[𝕜] F}
    (hf : ∀ x, Continuous (fun a => f a x)) :
    LowerSemicontinuous (fun a => eHsNorm (f a)) := by
  simp only [eHsNorm_def]
  refine lowerSemicontinuous_iSup fun n => lowerSemicontinuous_iSup fun x =>
    lowerSemicontinuous_iSup fun _ => Continuous.lowerSemicontinuous ?_
  fun_prop

section space

variable (𝕜 E F)

/-- The Hilbert–Schmidt norm as a `StrongerNorm`. -/
def hsStronger : StrongerNorm 𝕜 (E →L[𝕜] F) where
  gauge := eHsNorm
  enorm_le := enorm_le_eHsNorm
  add_le := eHsNorm_add_le
  smul := eHsNorm_smul
  lsc := lowerSemicontinuous_eHsNorm (f := id) (by fun_prop)

/-- Space of Hilbert–Schmidt operators, equipped with the Hilbert–Schmidt norm.
Use `.val` for the underlying operator. -/
abbrev HS := (hsStronger 𝕜 E F).Space

/-- Inclusion into all operators. -/
def HS.valL : HS 𝕜 E F →L[𝕜] E →L[𝕜] F := (hsStronger 𝕜 E F).valL

end space

@[simp] theorem HS.valL_apply (T : HS 𝕜 E F) : HS.valL 𝕜 E F T = T.val := rfl

@[simp] theorem HS.isHS (T : HS 𝕜 E F) : IsHS T.val := T.finite

@[simp] theorem HS.hsNorm_val (T : HS 𝕜 E F) : hsNorm T.val = ‖T‖ := rfl

@[simp] theorem HS.eHsNorm_val (T : HS 𝕜 E F) : eHsNorm T.val = ‖T‖ₑ := T.enorm_eq.symm

@[simp] theorem eHsNorm_zero : eHsNorm (0 : E →L[𝕜] F) = 0 := (hsStronger 𝕜 E F).zero

@[simp] theorem eHsNorm_neg (T : E →L[𝕜] F) : eHsNorm (-T) = eHsNorm T :=
  (hsStronger 𝕜 E F).neg _

@[simp] theorem hsNorm_zero : hsNorm (0 : E →L[𝕜] F) = 0 := by simp [hsNorm]

@[simp] theorem hsNorm_neg (T : E →L[𝕜] F) : hsNorm (-T) = hsNorm T := by simp [hsNorm]

theorem hsNorm_smul (a : 𝕜) (T : E →L[𝕜] F) : hsNorm (a • T) = ‖a‖ * hsNorm T := by
  simp [hsNorm, eHsNorm_smul, ENNReal.toReal_mul]

namespace IsHS

variable {S : E →L[𝕜] F}

/-- Bundle a Hilbert–Schmidt operator. -/
def toHS (h : IsHS T) : HS 𝕜 E F := ⟨T, h⟩

@[simp] theorem val_toHS (h : IsHS T) : h.toHS.val = T := rfl

@[simp] theorem norm_toHS (h : IsHS T) : ‖h.toHS‖ = hsNorm T := rfl

@[simp] theorem zero : IsHS (0 : E →L[𝕜] F) := by simp [IsHS]

theorem neg (h : IsHS T) : IsHS (-T) := (-h.toHS).finite

theorem smul (h : IsHS T) (a : 𝕜) : IsHS (a • T) := (a • h.toHS).finite

theorem add (hS : IsHS S) (hT : IsHS T) : IsHS (S + T) := (hS.toHS + hT.toHS).finite

theorem sub (hS : IsHS S) (hT : IsHS T) : IsHS (S - T) := (hS.toHS - hT.toHS).finite

theorem sum {s : Finset ι} {T : ι → E →L[𝕜] F} (h : ∀ i ∈ s, IsHS (T i)) :
    IsHS (∑ i ∈ s, T i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem norm_le (h : IsHS T) : ‖T‖ ≤ hsNorm T := h.toHS.norm_val_le

theorem hsNorm_add_le (hS : IsHS S) (hT : IsHS T) :
    hsNorm (S + T) ≤ hsNorm S + hsNorm T :=
  norm_add_le hS.toHS hT.toHS

end IsHS

end OAI.NumberTheory.Langlands.Schatten
