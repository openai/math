module

import OAI.NumberTheory.Transcendence.Fields.Core
public import OAI.NumberTheory.Transcendence.MumfordTate.Example.Shape
public import OAI.NumberTheory.Transcendence.MumfordTate.G.CoreDefs
import OAI.NumberTheory.Transcendence.Groups.Affine.Fiber
import OAI.NumberTheory.Transcendence.Groups.Affine.Units
import OAI.NumberTheory.Transcendence.Groups.Group.Basic
import OAI.NumberTheory.Transcendence.Groups.RSys.Rational
public import OAI.NumberTheory.Transcendence.Groups.RSys.Generic

/-!
# Mumford–Tate group in the logarithms example

As in P1 ex:logs, calculate the Mumford–Tate group directly from the
Hodge structure. Crucial here is that there is *no* nontrivial splitting,
even along a one-dimensional rational line in the quotient of weight zero.

We do this in coordinates. The Hodge torus gives elements scaling the
Tate direction arbitrarily while fixing pointwise the graph of `-logs/τ`
(`Fil 0`). Thus:

* the kernel (shears) is a linear space: scale by conjugation;
* if too small, some rational combination vanishes on the kernel;
* taking Galois conjugates, the same combination of `logs/τ` is rational,
  contradicting linear independence.

Then, via the archimedean part of thm:G, upgrade linear independence
to algebraic independence.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Example

open MixedTate Groups Matrix
variable {ι : Type} [DecidableEq ι] [Fintype ι]

lemma twist_element (σ : GalC) (a : ℂˣ) (b : ι → ℂ) :
    twist σ (element a b) = element (twist σ a) (twist σ b) := by
  apply Units.ext
  apply Matrix.ext
  rintro (_|i) (_|j) <;> simp [twist_gl_eq_map, element_val]
  rfl

omit [Fintype ι] in
lemma regular_shape {X : Type} [Preaffine X]
    {a : X → ℂ} {b : X → ι → ℂ} (ha : Regular a) (hb : Regular b) :
    Regular (fun x => shape (a x) (b x)) := by
  apply regular_matrix
  rintro (_|i) (_|j) <;> simp <;> fun_prop

lemma regular_element :
    Regular (fun p : ℂˣ × (ι → ℂ) => element p.1 p.2) := by
  rw [regular_units_iff]
  constructor
  · exact regular_shape (by fun_prop) (by fun_prop)
  · simp only [element_inv, element_val, ← Units.val_inv_eq_inv_val]
    apply regular_shape <;> fun_prop

lemma injective_element :
    Function.Injective (fun p : ℂˣ × (ι → ℂ) => element p.1 p.2) := by
  intro p q he
  exact Prod.ext (Units.ext congr($(he) none none)) (funext fun j => congr($(he) none (some j)))

lemma group_definedOver : DefinedOver ℚ (group ι : Set (GL (Option ι) ℂ)) := by
  rintro σ _ _ ⟨p, rfl⟩
  rw [twist_element]
  exact element_mem ..

lemma zClosed_group : ZClosed (group ι : Set (GL (Option ι) ℂ)) := by
  apply ZConstructible.zClosed_subgroup
  rw [group_eq_range]
  exact regular_element.zConstructible_range

lemma zdim_group :
    zdim (group ι : Set (GL (Option ι) ℂ)) = Fintype.card (Option ι) := by
  rw [group_eq_range, regular_element.zdim_range_of_injective injective_element,
    zdim_univ_prod, zdim_univ_units, zdim_univ_pi_complex,
    Fintype.card_option, Nat.card_eq_fintype_card, add_comm]

lemma conjugate_element_one (a : ℂˣ) (b c : ι → ℂ) :
    element a b * element 1 c * (element a b)⁻¹ =
      element 1 ((a : ℂ) • c) := by
  simp [element_inv, element_mul, smul_smul]

lemma mul_element_inv (a : ℂˣ) (b c : ι → ℂ) :
    element a b * (element a c)⁻¹ = element 1 (b - c) := by
  simp [element_inv, element_mul, smul_smul, sub_eq_add_neg, add_comm]

variable (logs : ι → ℂ)

lemma scale_in_mt (a : ℂˣ) :
    element a (((a : ℂ) - 1) • (tatePeriod⁻¹ • logs)) ∈ (system logs).mt id := by
  simpa [system_T] using (system logs).T_mem_mt id (a⁻¹, 1)

/-- Kernel of the scale projection, as a vector subspace of shears. -/
def kernel : Submodule ℂ (ι → ℂ) where
  carrier := {b | element 1 b ∈ (system logs).mt id}
  zero_mem' := by simp
  add_mem' := by
    intro b c hb hc
    have := ((system logs).mt id).mul_mem hc hb
    simpa [element_mul] using this
  smul_mem' := by
    intro a b hb
    rcases eq_or_ne a 0 with rfl|ha
    · simp
    lift a to ℂˣ using isUnit_iff_ne_zero.mpr ha
    have h := scale_in_mt logs a
    change element 1 ((a : ℂ) • b) ∈ (system logs).mt id
    rw [← conjugate_element_one _ (((a : ℂ) - 1) • (tatePeriod⁻¹ • logs))]
    exact mul_mem (mul_mem h hb) (inv_mem h)

lemma mem_kernel (b) : b ∈ kernel logs ↔ element 1 b ∈ (system logs).mt id := Iff.rfl

lemma defined_kernel : DefinedOver ℚ (kernel logs : Set (ι → ℂ)) := by
  intro σ hσ b hb
  change twist σ b ∈ kernel logs
  have h := (system logs).definedOver_mt id σ hσ ((mem_kernel _ b).mp hb)
  simpa [twist_element, mem_kernel] using h

lemma shear_in_kernel (σ : GalC) :
    twist σ (tatePeriod⁻¹ • logs) - (tatePeriod⁻¹ • logs) ∈ kernel logs := by
  let a := Units.mk0 (2 : ℂ) (by norm_num)
  have ha : twist σ a = a := Units.ext (map_ofNat σ 2)
  have h₁ : element a (tatePeriod⁻¹ • logs) ∈ (system logs).mt id := by
    simpa [a, show (2 : ℂ)-1=1 by norm_num] using scale_in_mt logs a
  have h₂ := (system logs).definedOver_mt id σ (.rat _) h₁
  rw [twist_element, ha] at h₂
  rw [mem_kernel, ← mul_element_inv a]
  exact mul_mem h₂ (inv_mem h₁)

private lemma kernel_relation (v : ι → ℂ) (hv : v ∈ dotPerp (kernel logs))
    (hr : IsRationalPoint ℚ v) :
    IsRationalPoint ℚ (v ⬝ᵥ (tatePeriod⁻¹ • logs)) := by
  intro σ hσ
  let b := tatePeriod⁻¹ • logs
  have h : v ⬝ᵥ twist σ b = v ⬝ᵥ b := by
    rw [← sub_eq_zero, ← dotProduct_sub]
    exact mem_dotPerp.mp hv _ (shear_in_kernel logs σ)
  calc
    twist σ (v ⬝ᵥ b) = twist σ v ⬝ᵥ twist σ b := by simp [dotProduct]
    _ = v ⬝ᵥ b := by rw [hr σ hσ, h]

lemma kernel_eq_top (hl : LinearIndependent ℚ (row logs)) :
    kernel logs = ⊤ := by
  apply dotPerp_injective
  rw [dotPerp_top]
  apply bot_unique
  apply (defined_kernel logs).dotPerp.le_of_rat
  intro v hv hr
  obtain ⟨r, h⟩ := isRationalPoint_iff.mp (kernel_relation logs v hv hr)
  rw [dotProduct_smul, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ tatePeriod_ne_zero] at h
  choose w hw using fun i => isRationalPoint_iff.mp (isRationalPoint_pi_iff.mp hr i)
  have relation : ∑ i : Option ι, i.elim (-r) w • row logs i = 0 := by
    rw [Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some, row, Algebra.smul_def, map_neg, hw, neg_mul]
    rw [mul_comm _ tatePeriod, h]
    exact neg_add_cancel _
  rw [Submodule.mem_bot]
  ext i
  have hwi : w i = 0 := Fintype.linearIndependent_iff.mp hl _ relation (some i)
  rw [← hw, hwi, map_zero, Pi.zero_apply]

/-- MT is the full group of matrices of this shape. -/
theorem mt_eq (hl : LinearIndependent ℚ (row logs)) :
    (system logs).mt id = group ι := by
  apply le_antisymm
  · refine (system logs).mt_minimal id zClosed_group group_definedOver (fun t => ?_)
    rw [system_T]
    exact element_mem ..
  · rintro _ ⟨⟨a,b⟩,rfl⟩
    let c := ((a : ℂ) - 1) • (tatePeriod⁻¹ • logs)
    have hb : b - c ∈ kernel logs := by rw [kernel_eq_top logs hl]; trivial
    rw [mem_kernel, ← mul_element_inv a] at hb
    have hc : element a c ∈ (system logs).mt id := scale_in_mt logs a
    simpa only [inv_mul_cancel_right] using mul_mem hb hc

/-- The period field is the field generated by the row. -/
lemma matrixField_eq :
    matrixField qbar (system logs).P = IntermediateField.adjoin qbar (Set.range (row logs)) := by
  apply le_antisymm
  · rw [matrixField_le_iff, system_P]
    intro i j
    cases i with
    | none => exact IntermediateField.subset_adjoin _ _ (Set.mem_range_self (f := row logs) j)
    | some i =>
      rw [element_val, shape_some]
      split <;> simp
  · rw [IntermediateField.adjoin_le_iff, Set.range_subset_iff]
    intro j
    rw [← system_row]
    exact matrixField_mem qbar (system logs).P none j

/-- Applying period genericity to the above group computation. -/
theorem independent (hl : LinearIndependent ℚ (row logs))
    (hc : (system logs).HComparison) :
    AlgebraicIndependent qbar (row logs) := by
  apply IntermediateField.ai_of_le_trdeg
  rw [← matrixField_eq, hc.generic.trdeg, hc.group_eq, mt_eq logs hl, zdim_group, Cardinal.mk_fintype]

end OAI.NumberTheory.Transcendence.MumfordTate.Example
