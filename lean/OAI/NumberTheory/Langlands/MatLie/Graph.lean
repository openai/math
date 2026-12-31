module

public import OAI.NumberTheory.Langlands.MatLie.Subgroup
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# One-parameter subgroups via graphs
-/

open Filter Topology NormedSpace

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.MatLie

attribute [local instance 80] ratAlgebra

variable {A B : Type*} [NormedRing A] [NormedRing B]
  [NormedAlgebra ℝ A] [NormedAlgebra ℝ B]
  {G : Type*} [Group G] [TopologicalSpace G]

namespace LinEmb

omit [NormedAlgebra ℝ A] [NormedAlgebra ℝ B] in
def graph (E : LinEmb G A) (f : G →ₜ* B) : LinEmb G (A × B) where
  r := E.r.prod f.toMonoidHom
  embedding := .of_comp (E.embedding.continuous.prodMk f.continuous) continuous_fst E.embedding

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]

lemma flow_graph (E : LinEmb G A) (f : G →ₜ* B) (u : ℝ → G) {x : A} {y : B}
    (h : ∀ t : ℝ, E.r (u t) = exp (t • x)) :
    (E.graph f).Flow (x, y) ↔ ∀ t : ℝ, f (u t) = exp (t • y) := by
  constructor
  · intro hg t
    obtain ⟨g, e⟩ := hg t
    change (E.r g, f g) = _ at e
    have eg : g = u t := E.embedding.injective (by
      rw [h]
      simpa using congrArg Prod.fst e)
    subst g
    simpa using congrArg Prod.snd e
  · intro hf t
    refine ⟨u t, ?_⟩
    change (E.r _, f _) = _
    ext <;> simp [h, hf]

end LinEmb

/-- Any continuous one-parameter group in a finite-dimensional Banach algebra
is an exponential. Apply the closed subgroup theorem to its graph. -/
lemma one_parameter [FiniteDimensional ℝ A] (f : Multiplicative ℝ →ₜ* A) :
    ∃ x : A, ∀ t : ℝ, f (.ofAdd t) = exp (t • x) := by
  let E : LinEmb (Multiplicative ℝ) ℝ :=
    ⟨⟨⟨fun t ↦ Real.exp t.toAdd, Real.exp_zero⟩, fun _ _ ↦ Real.exp_add ..⟩,
      (Real.expPartialHomeomorph.isOpenEmbedding rfl).isEmbedding⟩
  let S := E.graph f
  let r (t : ℝ) := S.r (.ofAdd t)
  have hr : Tendsto r (𝓝[≠] 0) (𝓝 1) := by
    rw [← S.r.map_one]
    exact (S.embedding.continuous.tendsto 1).mono_left nhdsWithin_le_nhds
  have nz : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t, ht, hu, hv⟩ := (nz.and
    (hr.eventually (S.flow_mlog.and eventually_exp_mlog))).exists
  let w := t⁻¹ • mlog (r t)
  have hf : S.Flow w := S.flow_smul (hu ⟨_, rfl⟩) _
  have hm : (mlog (r t)).1 = t := Real.exp_injective (by
    rw [Real.exp_eq_exp_ℝ, ← Prod.fst_exp, hv, ← Real.exp_eq_exp_ℝ]
    rfl)
  have hw : w.1 = 1 := by
    change t⁻¹ * (mlog (r t)).1 = _
    rw [hm, inv_mul_cancel₀ ht]
  have he (s : ℝ) : E.r (.ofAdd s) = exp (s • w.1) := by
    rw [hw, smul_eq_mul, mul_one, ← Real.exp_eq_exp_ℝ]
    rfl
  exact ⟨w.2, (E.flow_graph _ _ he).mp hf⟩

end OAI.NumberTheory.Langlands.MatLie
