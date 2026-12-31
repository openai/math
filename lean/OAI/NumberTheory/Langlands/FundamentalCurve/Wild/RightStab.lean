module

public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Right stabilizer of a measure
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace FundamentalCurve.Wild

open MeasureTheory Set Topology Function
open scoped ENNReal Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

def rightStab (μ : Measure G) : Subgroup G where
  carrier := {x | μ.map (· * x) = μ}
  one_mem' := by simp
  mul_mem' := by
    simp only [mem_ofPred_eq]
    intro x y hx hy
    rw [show (· * (x * y)) = (· * y) ∘ (· * x) from funext fun _ => (mul_assoc ..).symm,
      ← Measure.map_map (by fun_prop) (by fun_prop), hx,hy]
  inv_mem' := by
    simp only [mem_ofPred_eq]
    intro x hx
    conv_lhs => rw [← hx]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def]

lemma mem_rightStab (μ : Measure G) (x : G) :
    x ∈ rightStab μ ↔ μ.map (· * x) = μ := Iff.rfl

lemma normal_rightStab (μ : Measure G) (h : ∀ y, μ.map (fun z => y * z * y⁻¹) = μ) :
    (rightStab μ).Normal where
  conj_mem x hx y := by
    rw [mem_rightStab] at hx ⊢
    conv_lhs => rw [← h y]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    let f : G → G := fun z => y * z * y⁻¹
    rw [show (· * (y * x * y⁻¹)) ∘ f = f ∘ (· * x) by ext; simp [f,mul_assoc]]
    unfold f
    rw [← Measure.map_map (by fun_prop) (by fun_prop), hx,h]

variable [T2Space G] [SecondCountableTopology G] [LocallyCompactSpace G]

/-- Tube criterion. -/
lemma rightStab_of_tube (μ : Measure G) [IsFiniteMeasure μ] (x : G)
    (h : ∀ A B U : Set G, IsCompact A → IsOpen B → U ∈ 𝓝 x → A * U ⊆ B → μ A ≤ μ B) :
    x ∈ rightStab μ := by
  rw [mem_rightStab]
  apply Measure.eq_of_le_of_measure_univ_eq
  · intro S
    rw [S.measure_eq_iInf_isOpen μ]
    refine le_iInf fun B => le_iInf₂ fun hSB hB => (measure_mono hSB).trans ?_
    rw [Measure.map_apply (by fun_prop) hB.measurableSet,
      (hB.preimage (by fun_prop)).measure_eq_iSup_isCompact]
    refine iSup_le fun A => iSup₂_le fun hAB hA => ?_
    obtain ⟨D,U,-,hU,hD,hx,hsub⟩ := generalized_tube_lemma hA
      (isCompact_singleton (x := x)) (hB.preimage continuous_mul)
      (by rintro ⟨_,_⟩ ⟨ha,rfl⟩; exact hAB ha)
    apply h A B U hA hB (hU.mem_nhds (hx rfl))
    rintro _ ⟨a,ha,u,hu,rfl⟩
    exact hsub (show (a,u) ∈ D ×ˢ U from ⟨hD ha,hu⟩)
  · rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ]

lemma isClosed_rightStab (μ : Measure G) [IsFiniteMeasure μ] :
    IsClosed (rightStab μ : Set G) := by
  apply isClosed_of_closure_subset
  intro x hx
  apply rightStab_of_tube
  intro A B U _ hB hU hsub
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff_nhds.mp hx _ hU
  have := (mem_rightStab _ _).mp hy'
  conv_rhs => rw [← this, Measure.map_apply (by fun_prop) hB.measurableSet]
  exact measure_mono (fun _ ha => hsub ⟨_,ha,_,hy,rfl⟩)

end OAI.NumberTheory.Langlands.FundamentalCurve.Wild
