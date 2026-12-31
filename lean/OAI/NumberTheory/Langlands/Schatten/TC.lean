module

public import OAI.NumberTheory.Langlands.UnitBesselFamilies
public import OAI.NumberTheory.Langlands.StrongerNorm

/-! # The trace norm and space of trace-class operators -/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace OAI.NumberTheory.Langlands.Schatten

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

variable {T : E →L[𝕜] F} {ι : Type*} {x : ι → E}
variable {y : ι → F}

theorem eTraceNorm_le_iff {b : ℝ≥0∞} :
    eTraceNorm T ≤ b ↔
      ∀ (n : ℕ) (x : Fin n → E), Bessel 𝕜 x → ∀ y : Fin n → F, Bessel 𝕜 y →
        ∑ i, ‖inner 𝕜 (y i) (T (x i))‖ₑ ≤ b := by
  simp_rw [eTraceNorm, iSup_le_iff]

theorem Bessel.sum_le_eTraceNorm (hx : Bessel 𝕜 x) (hy : Bessel 𝕜 y)
    (s : Finset ι) (T : E →L[𝕜] F) :
    ∑ i ∈ s, ‖inner 𝕜 (y i) (T (x i))‖ₑ ≤ eTraceNorm T := by
  rw [← s.sum_attach, Finset.attach_eq_univ, ← (Fintype.equivFin s).symm.sum_comp]
  have hi := Subtype.val_injective.comp (Fintype.equivFin s).symm.injective
  exact eTraceNorm_le_iff.mp le_rfl _ _ (hx.comp hi) _ (hy.comp hi)

theorem Bessel.tsum_le_eTraceNorm (hx : Bessel 𝕜 x) (hy : Bessel 𝕜 y)
    (T : E →L[𝕜] F) :
    ∑' i, ‖inner 𝕜 (y i) (T (x i))‖ₑ ≤ eTraceNorm T := by
  rw [ENNReal.tsum_eq_iSup_sum]
  exact iSup_le fun s => hx.sum_le_eTraceNorm hy s _

theorem enorm_le_eTraceNorm (T : E →L[𝕜] F) : ‖T‖ₑ ≤ eTraceNorm T := by
  refine enorm_op_le fun x hx => ?_
  rw [← ofReal_norm, ← innerSL_apply_norm 𝕜, ofReal_norm]
  refine enorm_op_le fun y hy => ?_
  rw [innerSL_apply_apply, enorm_inner_symm]
  simpa using (bessel_one 𝕜 hx).sum_le_eTraceNorm (bessel_one 𝕜 hy) Finset.univ T

theorem eTraceNorm_add_le (S T : E →L[𝕜] F) :
    eTraceNorm (S + T) ≤ eTraceNorm S + eTraceNorm T := by
  refine eTraceNorm_le_iff.mpr fun n x hx y hy => le_trans ?_ (add_le_add
    (hx.sum_le_eTraceNorm hy Finset.univ S) (hx.sum_le_eTraceNorm hy Finset.univ T))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [add_apply, inner_add_right]
  exact enorm_add_le _ _

theorem eTraceNorm_smul (a : 𝕜) (T : E →L[𝕜] F) :
    eTraceNorm (a • T) = ‖a‖ₑ * eTraceNorm T := by
  simp_rw [eTraceNorm, ENNReal.mul_iSup, Finset.mul_sum, smul_apply,
    inner_smul_right, enorm_mul]

/-- Lower semicontinuity for weak operator convergence. -/
theorem lowerSemicontinuous_eTraceNorm {X : Type*} [TopologicalSpace X] {f : X → E →L[𝕜] F}
    (hf : ∀ x y, Continuous (fun a => inner 𝕜 y (f a x))) :
    LowerSemicontinuous (fun a => eTraceNorm (f a)) := by
  simp only [eTraceNorm_def]
  refine lowerSemicontinuous_iSup fun n => lowerSemicontinuous_iSup fun x =>
    lowerSemicontinuous_iSup fun _ => lowerSemicontinuous_iSup fun y =>
    lowerSemicontinuous_iSup fun _ => Continuous.lowerSemicontinuous ?_
  fun_prop

section space

variable (𝕜 E F)

/-- The trace norm as a `StrongerNorm`. -/
def traceStronger : StrongerNorm 𝕜 (E →L[𝕜] F) where
  gauge := eTraceNorm
  enorm_le := enorm_le_eTraceNorm
  add_le := eTraceNorm_add_le
  smul := eTraceNorm_smul
  lsc := lowerSemicontinuous_eTraceNorm (f := id) (by fun_prop)

/-- Space of trace-class operators, equipped with the trace norm.
Use `.val` for the underlying operator. -/
abbrev TC := (traceStronger 𝕜 E F).Space

/-- Inclusion into all operators. -/
def TC.valL : TC 𝕜 E F →L[𝕜] E →L[𝕜] F := (traceStronger 𝕜 E F).valL

end space

@[simp] theorem TC.valL_apply (T : TC 𝕜 E F) : TC.valL 𝕜 E F T = T.val := rfl

@[simp] theorem TC.isTraceClass (T : TC 𝕜 E F) : IsTraceClass T.val := T.finite

@[simp] theorem TC.traceNorm_val (T : TC 𝕜 E F) : traceNorm T.val = ‖T‖ := rfl

@[simp] theorem TC.eTraceNorm_val (T : TC 𝕜 E F) : eTraceNorm T.val = ‖T‖ₑ := T.enorm_eq.symm

@[simp] theorem eTraceNorm_zero : eTraceNorm (0 : E →L[𝕜] F) = 0 := (traceStronger 𝕜 E F).zero

@[simp] theorem eTraceNorm_neg (T : E →L[𝕜] F) : eTraceNorm (-T) = eTraceNorm T :=
  (traceStronger 𝕜 E F).neg _

@[simp] theorem traceNorm_zero : traceNorm (0 : E →L[𝕜] F) = 0 := by simp [traceNorm]

@[simp] theorem traceNorm_neg (T : E →L[𝕜] F) : traceNorm (-T) = traceNorm T := by simp [traceNorm]

theorem traceNorm_smul (a : 𝕜) (T : E →L[𝕜] F) : traceNorm (a • T) = ‖a‖ * traceNorm T := by
  simp [traceNorm, eTraceNorm_smul, ENNReal.toReal_mul]

namespace IsTraceClass

variable {S : E →L[𝕜] F}

/-- Bundle a trace-class operator. -/
def toTC (h : IsTraceClass T) : TC 𝕜 E F := ⟨T, h⟩

@[simp] theorem val_toTC (h : IsTraceClass T) : h.toTC.val = T := rfl

@[simp] theorem norm_toTC (h : IsTraceClass T) : ‖h.toTC‖ = traceNorm T := rfl

@[simp] theorem zero : IsTraceClass (0 : E →L[𝕜] F) := by simp [IsTraceClass]

theorem neg (h : IsTraceClass T) : IsTraceClass (-T) := (-h.toTC).finite

theorem smul (h : IsTraceClass T) (a : 𝕜) : IsTraceClass (a • T) := (a • h.toTC).finite

theorem add (hS : IsTraceClass S) (hT : IsTraceClass T) : IsTraceClass (S + T) :=
  (hS.toTC + hT.toTC).finite

theorem sub (hS : IsTraceClass S) (hT : IsTraceClass T) : IsTraceClass (S - T) :=
  (hS.toTC - hT.toTC).finite

theorem sum {s : Finset ι} {T : ι → E →L[𝕜] F} (h : ∀ i ∈ s, IsTraceClass (T i)) :
    IsTraceClass (∑ i ∈ s, T i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem norm_le (h : IsTraceClass T) : ‖T‖ ≤ traceNorm T := h.toTC.norm_val_le

theorem traceNorm_add_le (hS : IsTraceClass S) (hT : IsTraceClass T) :
    traceNorm (S + T) ≤ traceNorm S + traceNorm T :=
  norm_add_le hS.toTC hT.toTC

end IsTraceClass

end OAI.NumberTheory.Langlands.Schatten
