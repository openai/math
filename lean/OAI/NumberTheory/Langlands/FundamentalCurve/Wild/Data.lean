module

public import OAI.MeasureTheory.Langlands.MapOrZero

public import OAI.NumberTheory.Langlands.KernelDefs
public import OAI.NumberTheory.Langlands.FiniteOffOne

/-!
# Input to recover the upper filtration
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.Wild

open MeasureTheory.Langlands

open WeilDegree UpperRam _root_.MeasureTheory Set Topology Function
open scoped ENNReal Pointwise

section

variable {V : Type} [Group V] [TopologicalSpace V] [WeilDegree V]
  [MeasurableSpace V] [BorelSpace V] [T2Space V] [SecondCountableTopology V]
  [LocallyCompactSpace V] [UpperRam V]

variable (V) in
/-- Has jumps sufficiently often in every interval (each ratio infinite),
and is left continuous. -/
structure Rich : Prop where
  left (r : ℝ) : ram r = ⨅ s < r, ram (W := V) s
  thin (r s : ℝ) : 0 ≤ r → r < s →
    subHaar (ram r) (ram (W := V) s : Set V) = 0

variable (V) in
/-- Positive-depth locus. -/
def deep : Subgroup V where
  carrier := {x | ∃ r : ℝ, 0 < r ∧ x ∈ ram r}
  one_mem' := ⟨_,zero_lt_one,(ram _).one_mem⟩
  mul_mem' := by
    rintro _ _ ⟨r,r0,h⟩ ⟨s,s0,h'⟩
    exact ⟨_, lt_min r0 s0,(ram _).mul_mem (UpperRam.antitone (min_le_left ..) h)
      (UpperRam.antitone (min_le_right ..) h')⟩
  inv_mem' := by
    rintro _ ⟨r,r0,h⟩
    exact ⟨_, r0,(ram _).inv_mem h⟩


variable {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]
  [MeasurableSpace W] [BorelSpace W] [T2Space W] [SecondCountableTopology W]
  [LocallyCompactSpace W]

/-- Remainder with Artin projection and product inequality. -/
structure Law (π : W →ₜ* V) (σ : Measure W) : Prop where
  degree (x) : deg (π x) = deg x
  surj : Surjective π
  finite : FiniteOffOne σ
  proj (s) (hs : MeasurableSet s) (hoff : 1 ∉ s) : σ (π ⁻¹' s) = wildMeasure V s
  conj (x) : mapOrZero (fun y => x * y * x⁻¹) σ = σ
  mul {A B : Set W} : IsCompact A → IsCompact B →
    A ⊆ π ⁻¹' deep V → B ⊆ π ⁻¹' deep V → 1 ∉ A → 1 ∉ B → 1 ∉ A * B →
    min (σ A) (σ B) ≤ σ (A * B)

structure Output (π : W →ₜ* V) (σ : Measure W) [UpperRam W] : Prop where
  left (r : ℝ) : ram r = ⨅ s < r, ram (W := W) s
  image (r : ℝ) : (ram r).map π.toMonoidHom = ram r
  eq : σ = wildMeasure W

end

theorem Law.map_conj_eq
    {V : Type} [Group V] [TopologicalSpace V] [WeilDegree V]
    [MeasurableSpace V] [BorelSpace V] [T2Space V] [SecondCountableTopology V]
    [LocallyCompactSpace V] [UpperRam V]
    {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]
    [MeasurableSpace W] [BorelSpace W] [T2Space W] [SecondCountableTopology W]
    [LocallyCompactSpace W]
    {π : W →ₜ* V} {σ : Measure W} (h : Law π σ) (x : W) :
    σ.map (fun y ↦ x * y * x⁻¹) = σ :=
  (mapOrZero_eq_self_iff.mp (h.conj x)).2

end OAI.NumberTheory.Langlands.FundamentalCurve.Wild
