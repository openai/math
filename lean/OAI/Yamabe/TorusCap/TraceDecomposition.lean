module

public import OAI.Yamabe.TorusCap.LowModeAnalysis.BasepointCoordinates

namespace OAI

set_option autoImplicit false

public section
noncomputable section

namespace Yamabe.TorusCap
open Yamabe.Monopole

namespace TangentialTrace

/-! ### Spectral sectors -/

variable (t : TorusAngles) (s : SpectralComponent)

def part : Submodule ℝ TangentialTrace :=
  (projection t s - ContinuousLinearMap.id ℝ TangentialTrace).ker

theorem mem_part (u : TangentialTrace) : u ∈ part t s ↔ projection t s u = u :=
  sub_eq_zero

theorem isClosed_part : IsClosed (part t s : Set TangentialTrace) :=
  (projection t s - ContinuousLinearMap.id ℝ TangentialTrace).isClosed_ker

instance : CompleteSpace (part t s) := (isClosed_part t s).completeSpace_coe

def component : TangentialTrace →L[ℝ] part t s :=
  (projection t s).codRestrict _ fun u =>
    (mem_part ..).2 (by rw [projection_projection, ite_eq_left rfl])

theorem coe_component (u : TangentialTrace) :
    (component t s u : TangentialTrace) = projection t s u := by rfl

theorem projection_coe_self (v : part t s) : projection t s v = v := (mem_part ..).1 v.2

theorem projection_coe (s' : SpectralComponent) (v : part t s) :
    projection t s' v = if s' = s then (v : TangentialTrace) else 0 := by
  by_cases h : s' = s
  · rw [ite_eq_left h, h, projection_coe_self]
  · rw [ite_eq_right h, ← projection_coe_self t s v, projection_projection, ite_eq_right h]

theorem component_coe_self (v : part t s) : component t s v = v :=
  Subtype.ext (projection_coe_self ..)

theorem component_coe_of_ne {s s' : SpectralComponent} (v : part t s) (h : s' ≠ s) :
    component t s' v = 0 :=
  Subtype.ext ((projection_coe t s s' v).trans (ite_eq_right h))

theorem component_projection (s' : SpectralComponent) (u : TangentialTrace) :
    component t s (projection t s' u) = if s = s' then component t s u else 0 := by
  apply Subtype.ext
  rw [coe_component, projection_projection]
  split <;> rfl

/-! ### Hard sectors -/

abbrev pos := ↥(part t .positive)
@[expose] def positiveProjection : TangentialTrace →L[ℝ] pos t := component t .positive
@[expose] def ofP : pos t →L[ℝ] TangentialTrace := (part t .positive).subtypeL

theorem coe_p (u : TangentialTrace) :
    (positiveProjection t u : TangentialTrace) = projection t .positive u := coe_component ..
theorem ofP_apply (v : pos t) : ofP t v = v := rfl
theorem ofP_p (u : TangentialTrace) : ofP t
    (positiveProjection t u) = projection t .positive u := coe_p ..
@[simp] theorem p_projection (u : TangentialTrace) :
    positiveProjection t (projection t s u) = if .positive = s then positiveProjection t u else 0 := component_projection ..

abbrev neg := ↥(part t .negative)
@[expose] def negativeProjection : TangentialTrace →L[ℝ] neg t := component t .negative
@[expose] def ofN : neg t →L[ℝ] TangentialTrace := (part t .negative).subtypeL

theorem coe_n (u : TangentialTrace) :
    (negativeProjection t u : TangentialTrace) = projection t .negative u := coe_component ..
theorem ofN_apply (v : neg t) : ofN t v = v := rfl
theorem ofN_n (u : TangentialTrace) : ofN t
    (negativeProjection t u) = projection t .negative u := coe_n ..
@[simp] theorem n_projection (u : TangentialTrace) :
    negativeProjection t (projection t s u) = if .negative = s then negativeProjection t u else 0 := component_projection ..

abbrev longitudinal := ↥(part t .longitudinal)
@[expose] def longitudinalProjection : TangentialTrace →L[ℝ] longitudinal t := component t .longitudinal
@[expose] def ofL : longitudinal t →L[ℝ] TangentialTrace := (part t .longitudinal).subtypeL

theorem coe_l (u : TangentialTrace) :
    (longitudinalProjection t u : TangentialTrace) = projection t .longitudinal u := coe_component ..
theorem ofL_apply (v : longitudinal t) : ofL t v = v := rfl
theorem ofL_l (u : TangentialTrace) : ofL t
    (longitudinalProjection t u) = projection t .longitudinal u := coe_l ..
@[simp] theorem l_projection (u : TangentialTrace) :
    longitudinalProjection t (projection t s u) = if .longitudinal = s then longitudinalProjection t u else 0 := component_projection ..

theorem coulomb_iff (u : TangentialTrace) : Coulomb t u ↔ longitudinalProjection t u = 0 := by
  rw [← projection_longitudinal_eq_zero_iff, ← coe_l, Submodule.coe_eq_zero]

theorem parallel_iff (u : TangentialTrace) :
    Parallel t u ↔ positiveProjection t u = 0 ∧ negativeProjection t u = 0 ∧ longitudinalProjection t u = 0 := by
  rw [← projection_lowMode_eq_self_iff]
  constructor
  · intro h
    rw [← h]
    simp
  · rintro ⟨hp, hn, hl⟩
    simpa [← ofP_p, ← ofN_n, ← ofL_l, hp, hn, hl] using projection_split t u

/-! ### Low-mode sectors -/

open ContinuousLinearMap

theorem lowModeCoord_projection (u : TangentialTrace) :
    lowModeCoord t (projection t s u) = if .low = s then lowModeCoord t u else 0 := by
  rw [← lowModeCoord_projection_lowMode, projection_projection]
  split
  · exact lowModeCoord_projection_lowMode ..
  · exact map_zero _

theorem lowModeCoord_coe (v : part t s) (h : .low ≠ s) :
    lowModeCoord t v = 0 := by
  rw [← projection_coe_self t s v, lowModeCoord_projection, ite_eq_right h]

theorem component_lowModeIncl (v : LowModes.ModeCoordinates t) (h : s ≠ .low) :
    component t s (lowModeIncl t v) = 0 := by
  rw [← projection_lowMode_lowModeIncl, component_projection, ite_eq_right h]

def axialProjection : TangentialTrace →L[ℝ] LowModes.axialSpace t := fst ℝ _ _ ∘L lowModeCoord t
def ofX : LowModes.axialSpace t →L[ℝ] TangentialTrace := lowModeIncl t ∘L inl ℝ _ _

theorem axialProjection_apply (u : TangentialTrace) : axialProjection t u =
    (lowModeCoord t u).1 := by rfl
theorem ofX_apply (v : LowModes.axialSpace t) : ofX t v = lowModeIncl t (v, 0, 0) := by rfl

@[simp] theorem axialProjection_projection (u : TangentialTrace) :
    axialProjection t (projection t s u) = if .low = s then axialProjection t u else 0 := by
  rw [axialProjection_apply, lowModeCoord_projection]
  split <;> rfl

def transverseProjection : TangentialTrace →L[ℝ] LowModes.transverseSpace t :=
    fst ℝ _ _ ∘L snd ℝ _ _ ∘L lowModeCoord t
def ofZ : LowModes.transverseSpace t →L[ℝ] TangentialTrace := lowModeIncl t ∘L inr ℝ _ _ ∘L inl ℝ _ _

theorem transverseProjection_apply (u : TangentialTrace) : transverseProjection t u =
    (lowModeCoord t u).2.1 := by rfl
theorem ofZ_apply (v : LowModes.transverseSpace t) : ofZ t v = lowModeIncl t (0, v, 0) := by rfl

@[simp] theorem transverseProjection_projection (u : TangentialTrace) :
    transverseProjection t (projection t s u) = if .low = s then transverseProjection t u else 0 := by
  rw [transverseProjection_apply, lowModeCoord_projection]
  split <;> rfl

def spinorProjection : TangentialTrace →L[ℝ] LowModes.spinorSpace t :=
    snd ℝ _ _ ∘L snd ℝ _ _ ∘L lowModeCoord t
def ofW : LowModes.spinorSpace t →L[ℝ] TangentialTrace := lowModeIncl t ∘L inr ℝ _ _ ∘L inr ℝ _ _

theorem spinorProjection_apply (u : TangentialTrace) : spinorProjection t u =
    (lowModeCoord t u).2.2 := by rfl
theorem ofW_apply (v : LowModes.spinorSpace t) : ofW t v = lowModeIncl t (0, 0, v) := by rfl

@[simp] theorem spinorProjection_projection (u : TangentialTrace) :
    spinorProjection t (projection t s u) = if .low = s then spinorProjection t u else 0 := by
  rw [spinorProjection_apply, lowModeCoord_projection]
  split <;> rfl

theorem lowModeCoord_xyz (u : TangentialTrace) : lowModeCoord t u =
    (axialProjection t u, transverseProjection t u, spinorProjection t u) := by rfl

theorem coe_axialProjection (u : TangentialTrace) : (axialProjection t u : GaugeAlgebra) =
    (projection t .low u 0).connection 0 := lowModeCoord_axialProjection ..
theorem coe_transverseProjection (u : TangentialTrace) : (transverseProjection t u : ComplexAdjoint) =
    ComplexAdjoint.mk ((projection t .low u 0).connection 1) ((projection t .low u 0).connection 2) := lowModeCoord_transverseProjection ..
theorem coe_spinorProjection (u : TangentialTrace) : (spinorProjection t u : Spinor) =
    (projection t .low u 0).spinor := lowModeCoord_spinorProjection ..

/-! ### Sector-wise inclusions -/

@[simp] theorem p_lowModeIncl (v : LowModes.ModeCoordinates t) : positiveProjection t (lowModeIncl t v) = 0 :=
  component_lowModeIncl _ _ _ (by decide)
@[simp] theorem lowModeCoord_ofP (v : pos t) : lowModeCoord t (ofP t v) = 0 :=
  lowModeCoord_coe _ _ _ (by decide)

@[simp] theorem n_lowModeIncl (v : LowModes.ModeCoordinates t) : negativeProjection t (lowModeIncl t v) = 0 :=
  component_lowModeIncl _ _ _ (by decide)
@[simp] theorem lowModeCoord_ofN (v : neg t) : lowModeCoord t (ofN t v) = 0 :=
  lowModeCoord_coe _ _ _ (by decide)

@[simp] theorem l_lowModeIncl (v : LowModes.ModeCoordinates t) : longitudinalProjection t (lowModeIncl t v) = 0 :=
  component_lowModeIncl _ _ _ (by decide)
@[simp] theorem lowModeCoord_ofL (v : longitudinal t) : lowModeCoord t (ofL t v) = 0 :=
  lowModeCoord_coe _ _ _ (by decide)

@[simp] theorem axialProjection_lowModeIncl (v : LowModes.ModeCoordinates t) : axialProjection t (lowModeIncl t v) = v.1 := by
  rw [axialProjection_apply, lowModeCoord_lowModeIncl]
@[simp] theorem lowModeCoord_ofX (v : LowModes.axialSpace t) : lowModeCoord t (ofX t v) = (v, 0, 0) :=
  lowModeCoord_lowModeIncl ..

@[simp] theorem transverseProjection_lowModeIncl (v : LowModes.ModeCoordinates t) : transverseProjection t (lowModeIncl t v) = v.2.1 := by
  rw [transverseProjection_apply, lowModeCoord_lowModeIncl]
@[simp] theorem lowModeCoord_ofZ (v : LowModes.transverseSpace t) : lowModeCoord t (ofZ t v) = (0, v, 0) :=
  lowModeCoord_lowModeIncl ..

@[simp] theorem spinorProjection_lowModeIncl (v : LowModes.ModeCoordinates t) : spinorProjection t (lowModeIncl t v) = v.2.2 := by
  rw [spinorProjection_apply, lowModeCoord_lowModeIncl]
@[simp] theorem lowModeCoord_ofW (v : LowModes.spinorSpace t) : lowModeCoord t (ofW t v) = (0, 0, v) :=
  lowModeCoord_lowModeIncl ..

@[simp] theorem p_ofP (v : pos t) : positiveProjection t (ofP t v) = v :=
  component_coe_self ..
@[simp] theorem p_ofN (v : neg t) : positiveProjection t (ofN t v) = 0 :=
  component_coe_of_ne _ _ (by decide)
@[simp] theorem p_ofL (v : longitudinal t) : positiveProjection t (ofL t v) = 0 :=
  component_coe_of_ne _ _ (by decide)
@[simp] theorem p_ofX (v : LowModes.axialSpace t) : positiveProjection t (ofX t v) = 0 :=
  p_lowModeIncl ..
@[simp] theorem p_ofZ (v : LowModes.transverseSpace t) : positiveProjection t (ofZ t v) = 0 :=
  p_lowModeIncl ..
@[simp] theorem p_ofW (v : LowModes.spinorSpace t) : positiveProjection t (ofW t v) = 0 :=
  p_lowModeIncl ..

@[simp] theorem n_ofP (v : pos t) : negativeProjection t (ofP t v) = 0 :=
  component_coe_of_ne _ _ (by decide)
@[simp] theorem n_ofN (v : neg t) : negativeProjection t (ofN t v) = v :=
  component_coe_self ..
@[simp] theorem n_ofL (v : longitudinal t) : negativeProjection t (ofL t v) = 0 :=
  component_coe_of_ne _ _ (by decide)
@[simp] theorem n_ofX (v : LowModes.axialSpace t) : negativeProjection t (ofX t v) = 0 :=
  n_lowModeIncl ..
@[simp] theorem n_ofZ (v : LowModes.transverseSpace t) : negativeProjection t (ofZ t v) = 0 :=
  n_lowModeIncl ..
@[simp] theorem n_ofW (v : LowModes.spinorSpace t) : negativeProjection t (ofW t v) = 0 :=
  n_lowModeIncl ..

@[simp] theorem l_ofP (v : pos t) : longitudinalProjection t (ofP t v) = 0 :=
  component_coe_of_ne _ _ (by decide)
@[simp] theorem l_ofN (v : neg t) : longitudinalProjection t (ofN t v) = 0 :=
  component_coe_of_ne _ _ (by decide)
@[simp] theorem l_ofL (v : longitudinal t) : longitudinalProjection t (ofL t v) = v :=
  component_coe_self ..
@[simp] theorem l_ofX (v : LowModes.axialSpace t) : longitudinalProjection t (ofX t v) = 0 :=
  l_lowModeIncl ..
@[simp] theorem l_ofZ (v : LowModes.transverseSpace t) : longitudinalProjection t (ofZ t v) = 0 :=
  l_lowModeIncl ..
@[simp] theorem l_ofW (v : LowModes.spinorSpace t) : longitudinalProjection t (ofW t v) = 0 :=
  l_lowModeIncl ..

@[simp] theorem axialProjection_ofP (v : pos t) : axialProjection t (ofP t v) = 0 :=
  congrArg (fun q : LowModes.ModeCoordinates t => q.1) (lowModeCoord_ofP t v)
@[simp] theorem axialProjection_ofN (v : neg t) : axialProjection t (ofN t v) = 0 :=
  congrArg (fun q : LowModes.ModeCoordinates t => q.1) (lowModeCoord_ofN t v)
@[simp] theorem axialProjection_ofL (v : longitudinal t) : axialProjection t (ofL t v) = 0 :=
  congrArg (fun q : LowModes.ModeCoordinates t => q.1) (lowModeCoord_ofL t v)
@[simp] theorem axialProjection_ofX (v : LowModes.axialSpace t) : axialProjection t (ofX t v) = v :=
  congrArg (fun q : LowModes.ModeCoordinates t => q.1) (lowModeCoord_ofX t v)
@[simp] theorem axialProjection_ofZ (v : LowModes.transverseSpace t) : axialProjection t (ofZ t v) = 0 :=
  congrArg (fun q : LowModes.ModeCoordinates t => q.1) (lowModeCoord_ofZ t v)
@[simp] theorem axialProjection_ofW (v : LowModes.spinorSpace t) : axialProjection t (ofW t v) = 0 :=
  congrArg (fun q : LowModes.ModeCoordinates t => q.1) (lowModeCoord_ofW t v)

@[simp] theorem transverseProjection_ofP (v : pos t) : transverseProjection t (ofP t v) = 0 :=
  congrArg (fun q : LowModes.ModeCoordinates t => q.2.1) (lowModeCoord_ofP t v)
@[simp] theorem transverseProjection_ofN (v : neg t) : transverseProjection t (ofN t v) = 0 :=
  congrArg (fun q : LowModes.ModeCoordinates t => q.2.1) (lowModeCoord_ofN t v)
@[simp] theorem transverseProjection_ofL (v : longitudinal t) : transverseProjection t (ofL t v) = 0 :=
  congrArg (fun q : LowModes.ModeCoordinates t => q.2.1) (lowModeCoord_ofL t v)
@[simp] theorem transverseProjection_ofX (v : LowModes.axialSpace t) : transverseProjection t (ofX t v) = 0 :=
  congrArg (fun q : LowModes.ModeCoordinates t => q.2.1) (lowModeCoord_ofX t v)
@[simp] theorem transverseProjection_ofZ (v : LowModes.transverseSpace t) : transverseProjection t (ofZ t v) = v :=
  congrArg (fun q : LowModes.ModeCoordinates t => q.2.1) (lowModeCoord_ofZ t v)
@[simp] theorem transverseProjection_ofW (v : LowModes.spinorSpace t) : transverseProjection t (ofW t v) = 0 :=
  congrArg (fun q : LowModes.ModeCoordinates t => q.2.1) (lowModeCoord_ofW t v)

@[simp] theorem spinorProjection_ofP (v : pos t) : spinorProjection t (ofP t v) = 0 :=
  congrArg (fun q : LowModes.ModeCoordinates t => q.2.2) (lowModeCoord_ofP t v)
@[simp] theorem spinorProjection_ofN (v : neg t) : spinorProjection t (ofN t v) = 0 :=
  congrArg (fun q : LowModes.ModeCoordinates t => q.2.2) (lowModeCoord_ofN t v)
@[simp] theorem spinorProjection_ofL (v : longitudinal t) : spinorProjection t (ofL t v) = 0 :=
  congrArg (fun q : LowModes.ModeCoordinates t => q.2.2) (lowModeCoord_ofL t v)
@[simp] theorem spinorProjection_ofX (v : LowModes.axialSpace t) : spinorProjection t (ofX t v) = 0 :=
  congrArg (fun q : LowModes.ModeCoordinates t => q.2.2) (lowModeCoord_ofX t v)
@[simp] theorem spinorProjection_ofZ (v : LowModes.transverseSpace t) : spinorProjection t (ofZ t v) = 0 :=
  congrArg (fun q : LowModes.ModeCoordinates t => q.2.2) (lowModeCoord_ofZ t v)
@[simp] theorem spinorProjection_ofW (v : LowModes.spinorSpace t) : spinorProjection t (ofW t v) = v :=
  congrArg (fun q : LowModes.ModeCoordinates t => q.2.2) (lowModeCoord_ofW t v)

/-! ### Splitting -/

abbrev Tuple := pos t × neg t × longitudinal t × LowModes.ModeCoordinates t

private def splitF : TangentialTrace →L[ℝ] Tuple t :=
  (positiveProjection t).prod ((negativeProjection t).prod ((longitudinalProjection t).prod (lowModeCoord t)))

private def splitB : Tuple t →L[ℝ] TangentialTrace :=
  (ofP t).coprod ((ofN t).coprod ((ofL t).coprod (lowModeIncl t)))

private theorem splitF_apply (u : TangentialTrace) :
    splitF t u = (positiveProjection t u, negativeProjection t u, longitudinalProjection t u, lowModeCoord t u) := by rfl

private theorem splitB_apply (q : Tuple t) :
    splitB t q = ofP t q.1 + (ofN t q.2.1 + (ofL t q.2.2.1 + lowModeIncl t q.2.2.2)) := by rfl

private theorem left : Function.LeftInverse (splitB t) (splitF t) := by
  intro u
  rw [splitB_apply, splitF_apply]
  simpa only [ofP_p, ofN_n, ofL_l, lowModeIncl_lowModeCoord, ← add_assoc] using projection_split t u

private theorem right : Function.RightInverse (splitB t) (splitF t) := by
  intro q
  rw [splitF_apply, splitB_apply]
  simp

def split : TangentialTrace ≃L[ℝ] Tuple t := .equivOfInverse _ _ (left t) (right t)

theorem split_apply (u : TangentialTrace) : split t u =
    (positiveProjection t u, negativeProjection t u, longitudinalProjection t u, axialProjection t u, transverseProjection t u, spinorProjection t u) := by rfl

@[expose] def mk (p₀ : pos t) (n₀ : neg t) (l₀ : longitudinal t)
    (x₀ : LowModes.axialSpace t) (z₀ : LowModes.transverseSpace t) (w₀ : LowModes.spinorSpace t) : TangentialTrace :=
  (split t).symm (p₀, n₀, l₀, x₀, z₀, w₀)

theorem ext_split {u v : TangentialTrace}
    (hp : positiveProjection t u = positiveProjection t v) (hn : negativeProjection t u = negativeProjection t v) (hl : longitudinalProjection t u = longitudinalProjection t v)
    (hx : axialProjection t u = axialProjection t v) (hz : transverseProjection t u = transverseProjection t v) (hw : spinorProjection t u = spinorProjection t v) :
    u = v := by
  apply (split t).injective
  rw [split_apply, split_apply, hp, hn, hl, hx, hz, hw]

private theorem all_split_symm (q : Tuple t) :
    let u := (split t).symm q
    q = (positiveProjection t u, negativeProjection t u, longitudinalProjection t u, axialProjection t u, transverseProjection t u, spinorProjection t u) :=
  ((split t).apply_symm_apply q).symm

@[simp] theorem p_split_symm (q : Tuple t) : positiveProjection t ((split t).symm q) = q.1 :=
  congrArg (fun r : Tuple t => r.1) (all_split_symm t q).symm

@[simp] theorem n_split_symm (q : Tuple t) : negativeProjection t ((split t).symm q) = q.2.1 :=
  congrArg (fun r : Tuple t => r.2.1) (all_split_symm t q).symm

@[simp] theorem l_split_symm (q : Tuple t) : longitudinalProjection t ((split t).symm q) = q.2.2.1 :=
  congrArg (fun r : Tuple t => r.2.2.1) (all_split_symm t q).symm

@[simp] theorem axialProjection_split_symm (q : Tuple t) : axialProjection t ((split t).symm q) = q.2.2.2.1 :=
  congrArg (fun r : Tuple t => r.2.2.2.1) (all_split_symm t q).symm

@[simp] theorem transverseProjection_split_symm (q : Tuple t) : transverseProjection t ((split t).symm q) = q.2.2.2.2.1 :=
  congrArg (fun r : Tuple t => r.2.2.2.2.1) (all_split_symm t q).symm

@[simp] theorem spinorProjection_split_symm (q : Tuple t) : spinorProjection t ((split t).symm q) = q.2.2.2.2.2 :=
  congrArg (fun r : Tuple t => r.2.2.2.2.2) (all_split_symm t q).symm

section
variable (p₀ : pos t) (n₀ : neg t) (l₀ : longitudinal t)
  (x₀ : LowModes.axialSpace t) (z₀ : LowModes.transverseSpace t) (w₀ : LowModes.spinorSpace t)

@[simp] theorem split_mk :
    split t (mk t p₀ n₀ l₀ x₀ z₀ w₀) = (p₀, n₀, l₀, x₀, z₀, w₀) :=
  (split t).apply_symm_apply _

@[simp] theorem p_mk : positiveProjection t (mk t p₀ n₀ l₀ x₀ z₀ w₀) = p₀ :=
  p_split_symm t (p₀, n₀, l₀, x₀, z₀, w₀)

@[simp] theorem n_mk : negativeProjection t (mk t p₀ n₀ l₀ x₀ z₀ w₀) = n₀ :=
  n_split_symm t (p₀, n₀, l₀, x₀, z₀, w₀)

@[simp] theorem l_mk : longitudinalProjection t (mk t p₀ n₀ l₀ x₀ z₀ w₀) = l₀ :=
  l_split_symm t (p₀, n₀, l₀, x₀, z₀, w₀)

@[simp] theorem axialProjection_mk : axialProjection t (mk t p₀ n₀ l₀ x₀ z₀ w₀) = x₀ :=
  axialProjection_split_symm t (p₀, n₀, l₀, x₀, z₀, w₀)

@[simp] theorem transverseProjection_mk : transverseProjection t (mk t p₀ n₀ l₀ x₀ z₀ w₀) = z₀ :=
  transverseProjection_split_symm t (p₀, n₀, l₀, x₀, z₀, w₀)

@[simp] theorem spinorProjection_mk : spinorProjection t (mk t p₀ n₀ l₀ x₀ z₀ w₀) = w₀ :=
  spinorProjection_split_symm t (p₀, n₀, l₀, x₀, z₀, w₀)

end

theorem mk_eta (u : TangentialTrace) :
    mk t (positiveProjection t u) (negativeProjection t u) (longitudinalProjection t u) (axialProjection t u) (transverseProjection t u) (spinorProjection t u) = u :=
  (split t).symm_apply_apply u

@[simp] theorem mk_zero : mk t 0 0 0 0 0 0 = 0 :=
  (split t).symm.map_zero

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (P : E →L[ℝ] pos t) (N : E →L[ℝ] neg t) (L : E →L[ℝ] longitudinal t)
  (X : E →L[ℝ] LowModes.axialSpace t) (Z : E →L[ℝ] LowModes.transverseSpace t) (W : E →L[ℝ] LowModes.spinorSpace t)

/-- Bundle an `mk` of continuous linear maps. -/
def mkL : E →L[ℝ] TangentialTrace :=
  (split t).symm.toContinuousLinearMap ∘L
    P.prod (N.prod (L.prod (X.prod (Z.prod W))))

@[simp] theorem mkL_apply (v : E) :
    mkL t P N L X Z W v = mk t (P v) (N v) (L v) (X v) (Z v) (W v) := by rfl
end

/-! ### Flag rejection -/

section
variable (rz : LowModes.transverseSpace t →L[ℝ] LowModes.transverseSpace t) (rw : LowModes.spinorSpace t →L[ℝ] LowModes.spinorSpace t)

def reject : TangentialTrace →L[ℝ] TangentialTrace :=
  mkL t 0 (negativeProjection t) (longitudinalProjection t) (axialProjection t) (rz ∘L transverseProjection t) (rw ∘L spinorProjection t)

theorem reject_apply (u : TangentialTrace) :
    reject t rz rw u =
    mk t 0 (negativeProjection t u) (longitudinalProjection t u) (axialProjection t u) (rz (transverseProjection t u)) (rw (spinorProjection t u)) := by rfl

@[simp] theorem p_reject (u : TangentialTrace) :
    positiveProjection t (reject t rz rw u) = 0 := by rw [reject_apply, p_mk]

@[simp] theorem n_reject (u : TangentialTrace) :
    negativeProjection t (reject t rz rw u) = negativeProjection t u := by rw [reject_apply, n_mk]

@[simp] theorem l_reject (u : TangentialTrace) :
    longitudinalProjection t (reject t rz rw u) = longitudinalProjection t u := by rw [reject_apply, l_mk]

@[simp] theorem axialProjection_reject (u : TangentialTrace) :
    axialProjection t (reject t rz rw u) = axialProjection t u := by rw [reject_apply, axialProjection_mk]

@[simp] theorem transverseProjection_reject (u : TangentialTrace) :
    transverseProjection t (reject t rz rw u) = rz (transverseProjection t u) := by rw [reject_apply, transverseProjection_mk]

@[simp] theorem spinorProjection_reject (u : TangentialTrace) :
    spinorProjection t (reject t rz rw u) = rw (spinorProjection t u) := by rw [reject_apply, spinorProjection_mk]

end

end TangentialTrace

/-! ### Incoming coordinates, exterior -/

open ContinuousLinearMap

namespace ChamberDegree
variable (t : TorusAngles)

/-- Modes incoming at exterior.
Also target of weak test row. -/
abbrev WeakBoundaryTarget :=
    TangentialTrace.neg t × TangentialTrace.longitudinal t × LowModes.axialSpace t

def weakLin : TangentialTrace →L[ℝ] WeakBoundaryTarget t :=
  (TangentialTrace.negativeProjection t).prod ((TangentialTrace.longitudinalProjection t).prod (TangentialTrace.axialProjection t))

def weakIncl : WeakBoundaryTarget t →L[ℝ] TangentialTrace :=
  TangentialTrace.mkL t 0 (fst ℝ _ _) (fst ℝ _ _ ∘L snd ℝ _ _) (snd ℝ _ _ ∘L snd ℝ _ _) 0 0

@[simp] theorem weakLin_apply (u : TangentialTrace) :
    weakLin t u = (TangentialTrace.negativeProjection t u, TangentialTrace.longitudinalProjection t u, TangentialTrace.axialProjection t u) := by rfl

@[simp] theorem weakIncl_apply (v : WeakBoundaryTarget t) :
    weakIncl t v = TangentialTrace.mk t 0 v.1 v.2.1 v.2.2 0 0 := by rfl

theorem weakLin_weakIncl (v : WeakBoundaryTarget t) : weakLin t (weakIncl t v) = v := by simp

/-- Exterior weak test row on an (uncentered) trace. -/
@[expose] def weakRow (u : TangentialTrace) : WeakBoundaryTarget t := weakLin t (u - referenceTrace t)

end ChamberDegree

/-! ### Incoming coordinates, cap -/

namespace Cigar
variable (t : TorusAngles)

/-- Modes incoming at cap, in the case of no spinor resonance. -/
abbrev IncomingTrace := TangentialTrace.pos t × TangentialTrace.longitudinal t × LowModes.transverseSpace t

def proj : TangentialTrace →L[ℝ] IncomingTrace t :=
  (TangentialTrace.positiveProjection t).prod ((TangentialTrace.longitudinalProjection t).prod (TangentialTrace.transverseProjection t))

def incl : IncomingTrace t →L[ℝ] TangentialTrace :=
  TangentialTrace.mkL t (fst ℝ _ _) 0 (fst ℝ _ _ ∘L snd ℝ _ _) 0 (snd ℝ _ _ ∘L snd ℝ _ _) 0

@[simp] theorem proj_apply (u : TangentialTrace) :
    proj t u = (TangentialTrace.positiveProjection t u, TangentialTrace.longitudinalProjection t u, TangentialTrace.transverseProjection t u) := by rfl

@[simp] theorem incl_apply (v : IncomingTrace t) :
    incl t v = TangentialTrace.mk t v.1 0 v.2.1 0 v.2.2 0 := by rfl

theorem proj_incl (v : IncomingTrace t) : proj t (incl t v) = v := by simp

end Cigar
end Yamabe.TorusCap

end

end

end OAI
