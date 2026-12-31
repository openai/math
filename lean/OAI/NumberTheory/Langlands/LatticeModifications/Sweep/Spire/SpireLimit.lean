module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Spire
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Closing a spire
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open Polynomial Filter Topology

namespace Spire

variable {d : ℕ} {l : ℝ} {f : ℚ → ℝ → Prop}


lemma of_limit {I : Type*} {U : Filter I} [U.NeBot]
    {L : I → ℝ} {g : I → ℚ → ℝ → Prop}
    (h : ∀ᶠ i in U, Spire d (L i) (g i))
    (lim : Tendsto L U (𝓝 l))
    (pass : ∀ ⦃a b⦄, f a b → ∃ B : I → ℝ,
      Tendsto B U (𝓝 b) ∧ ∀ᶠ i in U, g i a (B i)) :
    Spire d l f := by
  let J := Option {p : ℚ × ℝ // f p.1 p.2}
  let x (j : J) : ℝ := Option.elim j 0 fun p => (p.val.1 : ℝ)
  let y (j : J) : ℝ := Option.elim j l fun p => p.val.2
  let S := degreeLE ℝ (d : WithBot ℕ)
  let m : S →ₗ[ℝ] (J → ℝ) :=
    LinearMap.pi fun j => (leval (x j)).comp S.subtype
  have hh : ∀ᶠ i in U, ∃ p : S, p.val.eval 0 = L i ∧
      ∀ ⦃a b⦄, g i a b → p.val.eval (a:ℝ) = b := by
    filter_upwards [h] with _ ⟨p,h₁,h₂,h₃⟩
    exact ⟨⟨p, mem_degreeLE.mpr (natDegree_le_iff_degree_le.mp h₁)⟩, h₂,h₃⟩
  obtain ⟨v,V,o⟩ := eventually_iff_exists_mem.mp hh
  choose! p p0 pg using o
  have cv : Tendsto (fun i => m (p i)) U (𝓝 y) := by
    rw [tendsto_pi_nhds]
    rintro (_|⟨⟨a,b⟩,hab⟩)
    · apply lim.congr'
      filter_upwards [V] with i hi
      exact (p0 i hi).symm
    · obtain ⟨B,t,e⟩ := pass hab
      apply t.congr'
      filter_upwards [V,e] with i hi he
      exact (pg i hi he).symm
  have : Module.Finite ℝ S := by
    rw [show S = degreeLT ℝ (d+1) from degreeLT_succ_eq_degreeLE.symm]
    exact Module.Finite.equiv (degreeLTEquiv _ _).symm
  have hy : y ∈ LinearMap.range m :=
    (LinearMap.range m).closed_of_finiteDimensional.mem_of_tendsto cv
      (Eventually.of_forall fun _ => LinearMap.mem_range_self _ _)
  obtain ⟨q,eq⟩ := hy
  exact ⟨q.val,natDegree_le_iff_degree_le.mpr (mem_degreeLE.mp q.property),
    congrFun eq none,fun a b hab => congrFun eq (some ⟨⟨a,b⟩,hab⟩)⟩

end Spire
end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
