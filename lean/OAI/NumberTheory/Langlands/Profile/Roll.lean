module

public import OAI.NumberTheory.Langlands.Profile.Step
public import OAI.NumberTheory.Langlands.Digit.Period
public import Mathlib.Data.Finsupp.Order

/-!
# Rolling up a profile along a prime period

The result has finite support because profiles have compact support and the
group is finite. The index integer `k` corresponds to an input at log
frequency `u+k*logP`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set Function Multiplicative

namespace OAI.NumberTheory.Langlands.Profile
open Digit

variable {G : Type*} [Finite G] [TopologicalSpace G] [MeasurableSpace G]
  (X : Profile G) (p : ℕ) [Fact p.Prime]

omit [Finite G] in
theorem exists_timeBound :
    ∃ C, ∀ z : TimeGroup G, X z ≠ 0 → |toAdd z.1| ≤ C := by
  obtain ⟨C,hC⟩ := X.hasCompactSupport.exists_bound_of_continuousOn
    (continuous_toAdd.comp continuous_fst).continuousOn
  exact ⟨C, fun z hz ↦ Real.norm_eq_abs _ ▸ hC z (subset_closure hz)⟩

omit [Finite G] in
private theorem roll_bound (a b : ℝ) :
    ∃ s : Finset ℤ, ∀ u ∈ Icc a b, ∀ k : ℤ, ∀ g,
      X (ofAdd (u + k * logP p), g) ≠ 0 → k ∈ s := by
  obtain ⟨C,hC⟩ := X.exists_timeBound
  refine ⟨Finset.Icc ⌈(-C-b)/logP p⌉ ⌊(C-a)/logP p⌋, ?_⟩
  rintro u ⟨ha,hb⟩ k g hx
  obtain ⟨hk,hk'⟩ := abs_le.mp (hC _ hx)
  change -C ≤ u + _ at hk
  change u + _ ≤ C at hk'
  rw [Finset.mem_Icc]
  refine ⟨Int.ceil_le.mpr ((div_le_iff₀ (logP_pos p)).mpr ?_),
    Int.le_floor.mpr ((le_div_iff₀ (logP_pos p)).mpr ?_)⟩ <;> linarith

/-- At log frequency u, all samples contributing after periodization. -/
def roll (u : ℝ) : ℤ × G →₀ ℝ :=
  Finsupp.ofSupportFinite
    (fun z => X (ofAdd (u + z.1 * logP p), z.2))
    (by
      obtain ⟨s,h⟩ := roll_bound X p u u
      refine (s.finite_toSet.prod (finite_univ (α := G))).subset ?_
      rintro ⟨k,g⟩ hx
      exact ⟨h u (mem_Icc.mpr ⟨le_rfl,le_rfl⟩) k g hx, trivial⟩)

theorem roll_apply (u : ℝ) (z : ℤ × G) :
    X.roll p u z = X (ofAdd (u + z.1 * logP p), z.2) := rfl

theorem roll_support_bound (a b : ℝ) :
    ∃ s : Finset ℤ, ∀ u ∈ Icc a b, ∀ k ∉ s, ∀ g, X.roll p u (k, g) = 0 := by
  obtain ⟨s,h⟩ := roll_bound X p a b
  exact ⟨s,fun u hu k hk g => not_ne_iff.mp fun hx => hk (h u hu k g hx)⟩

theorem roll_nonneg (u : ℝ) : 0 ≤ X.roll p u := fun _ => X.nonneg_apply _

@[gcongr] theorem roll_mono {X Y : Profile G} (u : ℝ) (h : X ≤ Y) :
    X.roll p u ≤ Y.roll p u := fun _ => h _

@[simp] theorem roll_zero (u : ℝ) : (0 : Profile G).roll p u = 0 :=
  Finsupp.ext fun _ => rfl

@[simp] theorem roll_add (Y : Profile G) (u : ℝ) :
    (X + Y).roll p u = X.roll p u + Y.roll p u :=
  Finsupp.ext fun _ => rfl

@[simp] theorem roll_sup (Y : Profile G) (u : ℝ) :
    (X ⊔ Y).roll p u = X.roll p u ⊔ Y.roll p u :=
  Finsupp.ext fun _ => rfl

@[simp] theorem roll_inf (Y : Profile G) (u : ℝ) :
    (X ⊓ Y).roll p u = X.roll p u ⊓ Y.roll p u :=
  Finsupp.ext fun _ => rfl

theorem roll_shift (u : ℝ) (i k : ℤ) (g : G) :
    X.roll p (u + i * logP p) (k, g) = X.roll p u (k + i, g) := by
  simp only [roll_apply, Int.cast_add]
  rw [add_comm (k:ℝ), add_mul, add_assoc]

variable {X} in
theorem Step.roll_on (h : X.Step) (a b : ℝ) :
    StepOn (X.roll p) (Icc a b) := by
  obtain ⟨s,hs⟩ := X.roll_support_bound p a b
  have h' : StepOn (fun u (k : s) g => X.roll p u (k,g)) (Icc a b) := by
    refine StepOn.pi (fun k => h.step.comp (g := fun u => u+k*logP p) (mapsTo_univ ..) ?_)
    intro x
    simp only [← le_sub_iff_add_le]
    exact StepOn.mem_Iic _
  refine h'.of_fiber fun u hu v hv huv => Finsupp.ext ?_
  rintro ⟨k,g⟩
  by_cases hk : k ∈ s
  · exact congrFun (congrFun huv ⟨k,hk⟩) g
  rw [hs u hu k hk, hs v hv k hk]

variable {X} in
theorem Step.roll (h : X.Step) : StepOn (X.roll p) (slit p) :=
  (h.roll_on p _ _).mono Ioc_subset_Icc_self

end OAI.NumberTheory.Langlands.Profile
