module

public import OAI.NumberTheory.Langlands.EulerData.LFuncDefs
public import OAI.NumberTheory.Langlands.EulerData.Algebra
public import OAI.NumberTheory.Langlands.Conjugate

/-!
# Local factors attached to Euler data

This file collects API for the local factors and the functional equation without
assuming meromorphic continuation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped ComplexConjugate

namespace MerUnits

lemma conjugate_ofShifts (A : Multiset ℂ) :
    conjugate (ofShifts A) = ofShifts (A.map conj) := by
  simp [ofShifts, map_multiset_prod, conjugate_translate]

lemma conjugate_ofRoots {q : ℕ} (hq : 1 < q) (A : Multiset ℂ) :
    conjugate (ofRoots q A) = ofRoots q (A.map conj) := by
  ext s
  rw [conjugate_apply, ofRoots_apply hq, ofRoots_apply hq, map_inv₀, map_multiset_prod,
    Multiset.map_map, Multiset.map_map]
  congr 3
  funext a
  simp only [Function.comp_apply, map_sub, map_one, map_mul]
  rw [← map_neg, Complex.cpow_conj]
  · simp
  · simp [Real.pi_ne_zero.symm]

end MerUnits

namespace EulerData
open _root_.NumberField

variable {K : Type} [Field K] [NumberField K]
variable {ι : Type*} (u : Finset ι) (d : ι → EulerData K)
variable (D E : EulerData K) (s w : ℂ) (S : Finset (FinPlace K))

section LocalFinite

variable (v : FinPlace K)

lemma localFinite_apply :
    D.localFinite v s = ((D.roots v).map fun a ↦ 1 - a * (v.q : ℂ) ^ (-s)).prod⁻¹ :=
  MerUnits.ofRoots_apply v.one_lt_q ..

lemma ord_localFinite :
    (D.localFinite v).ord s = - ((D.roots v).count ((v.q : ℂ) ^ s) : ℤ) :=
  MerUnits.ord_ofRoots v.one_lt_q ..

lemma ord_localFinite_nonpos : (D.localFinite v).ord s ≤ 0 :=
  MerUnits.ord_ofRoots_nonpos v.one_lt_q ..

lemma HasGrowth.ord_localFinite {D : EulerData K} {a : ℝ} (h : D.HasGrowth a)
    {s : ℂ} (hs : a < s.re) :
    (D.localFinite v).ord s = 0 :=
  MerUnits.ord_ofRoots_eq_zero v.one_lt_q (h.norm_lt hs v)

lemma HasGrowth.localFinite_ne_zero {D : EulerData K} {a : ℝ} (h : D.HasGrowth a)
    {s : ℂ} (hs : a < s.re) : D.localFinite v s ≠ 0 :=
  (MerUnits.ord_eq_zero_iff ..).mp (h.ord_localFinite v hs)

lemma localFinite_translate :
    (D.translate w).localFinite v = (D.localFinite v).translate w :=
  (MerUnits.translate_ofRoots v.one_lt_q ..).symm

lemma localFinite_bar :
    D.bar.localFinite v = (D.localFinite v).conjugate :=
  (MerUnits.conjugate_ofRoots v.one_lt_q ..).symm

@[simp] lemma localFinite_one : (1 : EulerData K).localFinite v = 1 := by
  simp [localFinite]

@[simp] lemma localFinite_mul :
    (D * E).localFinite v = D.localFinite v * E.localFinite v := by
  simp [localFinite]

lemma localFinite_prod :
    (∏ i ∈ u, d i).localFinite v = ∏ i ∈ u, (d i).localFinite v := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert i u h ih => simp [h, ih]

open Classical in
lemma localFinite_omit :
    (D.omit S).localFinite v = if v ∈ S then 1 else D.localFinite v := by
  simp only [localFinite, roots_omit]
  split <;> simp

end LocalFinite

section Infinite

variable (v : InfinitePlace K)

lemma localInfinite_translate :
    (D.translate w).localInfinite v = (D.localInfinite v).translate w :=
  (MerUnits.translate_ofShifts ..).symm

lemma localInfinite_bar :
    D.bar.localInfinite v = (D.localInfinite v).conjugate :=
  (MerUnits.conjugate_ofShifts ..).symm

@[simp] lemma localInfinite_omit : (D.omit S).localInfinite v = D.localInfinite v := rfl

@[simp] lemma localInfinite_one : (1 : EulerData K).localInfinite v = 1 := by
  simp [localInfinite]

@[simp] lemma localInfinite_mul :
    (D * E).localInfinite v = D.localInfinite v * E.localInfinite v := by
  simp [localInfinite]

lemma localInfinite_prod :
    (∏ i ∈ u, d i).localInfinite v = ∏ i ∈ u, (d i).localInfinite v := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert i u h ih => simp [h, ih]

@[simp] lemma archFactor_one : (1 : EulerData K).archFactor = 1 := by
  simp [archFactor]

@[simp] lemma archFactor_mul :
    (D * E).archFactor = D.archFactor * E.archFactor := by
  simp [archFactor]

lemma archFactor_prod :
    (∏ i ∈ u, d i).archFactor = ∏ i ∈ u, (d i).archFactor := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert i u h ih => simp [h, ih]

lemma archFactor_eq_prod : D.archFactor = ∏ w, D.localInfinite w :=
  MerUnits.ofShifts_sum ..

lemma archFactor_translate :
    (D.translate w).archFactor = D.archFactor.translate w := by
  simp [archFactor, MerUnits.translate_ofShifts]

lemma archFactor_bar :
    D.bar.archFactor = D.archFactor.conjugate := by
  simp [archFactor, MerUnits.conjugate_ofShifts]

@[simp] lemma archFactor_omit : (D.omit S).archFactor = D.archFactor := rfl

lemma ord_archFactor_nonpos : D.archFactor.ord s ≤ 0 :=
  MerUnits.ord_ofShifts_nonpos ..

lemma ord_archFactor_eq_zero {s : ℂ} (h : ∀ μ ∈ D.shifts, 0 < s.re + μ.re) :
    D.archFactor.ord s = 0 :=
  MerUnits.ord_ofShifts_eq_zero h

lemma archFactor_apply :
    D.archFactor s = (D.shifts.map fun μ ↦ Complex.Gammaℝ (s + μ)).prod :=
  MerUnits.ofShifts_apply ..

lemma archFactor_ne_zero {s : ℂ} (h : ∀ μ ∈ D.shifts, 0 < s.re + μ.re) :
    D.archFactor s ≠ 0 :=
  (MerUnits.ord_eq_zero_iff ..).mp (D.ord_archFactor_eq_zero h)

lemma Tempered.ord_archFactor {D : EulerData K} (h : D.Tempered) {s : ℂ} (hs : 0 < s.re) :
    D.archFactor.ord s = 0 :=
  D.ord_archFactor_eq_zero fun μ hμ ↦ add_pos_of_pos_of_nonneg hs (h.shifts_nonneg μ hμ)

lemma Tempered.archFactor_ne_zero {D : EulerData K} (h : D.Tempered)
    {s : ℂ} (hs : 0 < s.re) : D.archFactor s ≠ 0 :=
  (MerUnits.ord_eq_zero_iff ..).mp (h.ord_archFactor hs)

open Filter

lemma eventually_pos_shifts :
    ∀ᶠ s in comap Complex.re atTop, ∀ μ ∈ D.shifts, 0 < s.re + μ.re := by
  have hf : Set.Finite {μ | μ ∈ D.shifts} := by simp
  refine (eventually_all_finite hf).mpr fun μ _ ↦ ?_
  filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (-μ.re))]
  exact fun _ h ↦ neg_lt_iff_pos_add.mp h

lemma eventually_archFactor_ne_zero :
    ∀ᶠ s in comap Complex.re atTop, D.archFactor s ≠ 0 :=
  D.eventually_pos_shifts.mono fun _ ↦ D.archFactor_ne_zero

end Infinite

section Conductor

@[simp] lemma conductorFactor_one : (1 : EulerData K).conductorFactor = 1 := by
  simp [conductorFactor]

@[simp] lemma conductorFactor_mul :
    (D * E).conductorFactor = D.conductorFactor * E.conductorFactor := by
  simp [conductorFactor, Real.log_mul D.conductor_pos.ne' E.conductor_pos.ne',
    add_div, MerUnits.expLinear_add]

lemma conductorFactor_prod :
    (∏ i ∈ u, d i).conductorFactor = ∏ i ∈ u, (d i).conductorFactor := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert i u h ih => simp [h, ih]

lemma conductorFactor_apply :
    D.conductorFactor s = (D.conductor : ℂ) ^ (s / 2) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast D.conductor_pos.ne'),
    conductorFactor, MerUnits.expLinear_apply, Complex.ofReal_log D.conductor_pos.le]
  congr 1
  ring

lemma norm_conductorFactor :
    ‖D.conductorFactor s‖ = D.conductor ^ (s.re / 2) := by
  rw [conductorFactor_apply, Complex.norm_cpow_eq_rpow_re_of_pos D.conductor_pos]
  simp

lemma conductorFactor_ne_zero : D.conductorFactor s ≠ 0 :=
  MerUnits.expLinear_ne_zero _ _

@[simp] lemma ord_conductorFactor : D.conductorFactor.ord s = 0 :=
  MerUnits.ord_expLinear ..

@[simp] lemma conductorFactor_translate :
    (D.translate w).conductorFactor = D.conductorFactor := rfl

@[simp] lemma conductorFactor_bar :
    D.bar.conductorFactor = D.conductorFactor := rfl

@[simp] lemma conductorFactor_omit :
    (D.omit S).conductorFactor = D.conductorFactor := rfl

@[simp] lemma conjugate_conductorFactor :
    D.conductorFactor.conjugate = D.conductorFactor := by simp [conductorFactor, map_ofNat]

lemma conductorFactor_add :
    D.conductorFactor (s + w) = D.conductorFactor s * D.conductorFactor w := by
  simp [conductorFactor, mul_add, Complex.exp_add]

lemma conj_conductorFactor :
    conj (D.conductorFactor s) = D.conductorFactor (conj s) := by
  simp [conductorFactor, ← Complex.exp_conj, map_ofNat]

/-- Value of the conductor factor as a unit. -/
def conductorUnit : ℂˣ := Units.mk0 _ (D.conductorFactor_ne_zero s)

@[simp] lemma conductorUnit_val : (D.conductorUnit s : ℂ) = D.conductorFactor s := rfl

lemma translate_conductorFactor :
    D.conductorFactor.translate w = MerUnits.const (D.conductorUnit w) * D.conductorFactor := by
  ext z
  simp [conductorFactor_add]
  exact mul_comm _ _

end Conductor

section Completed

lemma completed_apply_left {s : ℂ} (h : D.archFactor s ≠ 0) :
    D.completed s = D.conductorFactor s * D.archFactor s * D.L s := by
  rw [completed, mul_assoc, MerUnits.mul_apply_left (D.conductorFactor_ne_zero s),
    MerUnits.mul_apply_left h, mul_assoc]

lemma completed_apply_right {s : ℂ} (h : D.L s ≠ 0) :
    D.completed s = D.conductorFactor s * D.archFactor s * D.L s := by
  rw [completed, MerUnits.mul_apply_right _ h,
    MerUnits.mul_apply_left (D.conductorFactor_ne_zero s)]

lemma ord_completed :
    D.completed.ord s = D.archFactor.ord s + D.L.ord s := by simp [completed]

lemma ord_completed_le : D.completed.ord s ≤ D.L.ord s := by
  simpa [ord_completed] using D.ord_archFactor_nonpos s

lemma Tempered.ord_completed {D : EulerData K} (h : D.Tempered) {s : ℂ} (hs : 0 < s.re) :
    D.completed.ord s = D.L.ord s := by simp [D.ord_completed, h.ord_archFactor hs]

lemma completedCentered_eq :
    D.completedCentered = MerUnits.const (D.conductorUnit (-(1/2))) * D.completed := by
  rw [completedCentered, translate_conductorFactor, completed]
  simp only [mul_assoc]

lemma completedCentered_apply :
    D.completedCentered s = D.conductorFactor (-(1/2)) * D.completed s := by
  simp [completedCentered_eq]

@[simp] lemma ord_completedCentered :
    D.completedCentered.ord s = D.completed.ord s := by simp [completedCentered_eq]

end Completed

section FE

variable {D} {ε : ℂˣ}

lemma hasFE_of_eqn
    (h : ∀ s, D.completed s = ε * conj (D.completed (1 - conj s))) : D.HasFE ε := by
  refine ⟨?_, h⟩
  obtain ⟨z, hz⟩ := (D.completed.eventually_ne_zero 0).exists
  have hh := h z
  rw [h (1 - conj z)] at hh
  simp only [map_sub, map_one, starRingEnd_self_apply, sub_sub_cancel, map_mul] at hh
  have hh' := congrArg norm hh.symm
  rw [norm_mul, norm_mul, Complex.norm_conj, ← mul_assoc] at hh'
  have he : ‖(ε : ℂ)‖ * ‖(ε : ℂ)‖ = 1 :=
    mul_right_cancel₀ (norm_ne_zero_iff.mpr hz) (by rwa [one_mul])
  nlinarith [norm_nonneg (ε : ℂ)]

lemma hasFE_iff : D.HasFE ε ↔
    D.completed = MerUnits.const ε * (D.completed.reflect 1).conjugate := by
  constructor
  · intro h
    ext s
    simpa using h.eqn s
  · intro h'
    refine hasFE_of_eqn fun s ↦ ?_
    simpa using congrArg (fun f : MerUnits ↦ f s) h'

lemma HasFE.eq_mer (h : D.HasFE ε) :
    D.completed = MerUnits.const ε * (D.completed.reflect 1).conjugate :=
  hasFE_iff.mp h

lemma HasFE.unique (h : D.HasFE ε) {ε' : ℂˣ} (h' : D.HasFE ε') : ε = ε' :=
  Units.ext (congrArg (fun f : MerUnits ↦ f 0)
    (mul_right_cancel (h.eq_mer.symm.trans h'.eq_mer)))

lemma HasFE.ord (h : D.HasFE ε) :
    D.completed.ord s = D.completed.ord (1 - conj s) := by
  simpa using congrArg (fun f : MerUnits ↦ f.ord s) h.eq_mer

lemma HasFE.norm (h : D.HasFE ε) :
    ‖D.completed s‖ = ‖D.completed (1 - conj s)‖ := by
  simpa [h.norm_eq_one] using congrArg (‖·‖) (h.eqn s)

lemma hasFE_iff_centered : D.HasFE ε ↔
    ∀ s, D.completedCentered s = ε * conj (D.completedCentered (1 - conj s)) := by
  simp only [completedCentered_apply, map_mul, conj_conductorFactor, map_neg,
    map_div₀, map_one, map_ofNat]
  simp only [mul_left_comm (ε : ℂ) (D.conductorFactor _),
    mul_right_inj' (D.conductorFactor_ne_zero _)]
  exact ⟨HasFE.eqn, hasFE_of_eqn⟩

lemma HasFE.eqn_centered (h : D.HasFE ε) :
    D.completedCentered s = ε * conj (D.completedCentered (1 - conj s)) :=
  hasFE_iff_centered.mp h s

end FE
end OAI.NumberTheory.Langlands.EulerData
