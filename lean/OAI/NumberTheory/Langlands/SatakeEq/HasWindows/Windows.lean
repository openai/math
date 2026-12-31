module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A Frobenius span principle (P6, ex:span)

Shortcut replacing Bohr compactification and exponential-polynomial argument:
images in any finite-dimensional algebra still span upon restricting to a Frobenius set
if the latter moves to density under left translations.
-/

public section

namespace OAI.NumberTheory.Langlands.SatakeEq

open Filter Topology Set

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Every nonempty open set meets every sufficiently late translate of `s`,
for some common (nontrivial) filter on translations. -/
@[expose] def HasWindows (s : Set G) : Prop :=
  ∃ l : Filter G, l.NeBot ∧ ∀ U : Set G, IsOpen U → U.Nonempty →
    ∀ᶠ g in l, ∃ x ∈ s, g * x ∈ U

namespace HasWindows

variable {s : Set G}

lemma of_filter {α : Type*} (l : Filter α) [l.NeBot] (t : α → G)
    (h : ∀ U : Set G, IsOpen U → U.Nonempty → ∀ᶠ a in l, ∃ x ∈ s, t a * x ∈ U) :
    HasWindows s :=
  ⟨map t l, inferInstance, h⟩

lemma simultaneous (hs : HasWindows s) {ι : Type*} [Finite ι]
    (a : ι → G) {S : Set (ι → G)} (hS : S ∈ 𝓝 a) :
    ∃ g : G, ∃ x : ι → G, (∀ i, x i ∈ s) ∧ (fun i ↦ g * x i) ∈ S := by
  obtain ⟨l, hne, hl⟩ := hs
  rw [nhds_pi] at hS
  obtain ⟨I, -, U, hu, hsub⟩ := Filter.mem_pi.mp hS
  have : ∀ᶠ g in l, ∀ i, ∃ x ∈ s, g * x ∈ interior (U i) :=
    eventually_all.mpr fun i => hl _ isOpen_interior ⟨_, mem_interior_iff_mem_nhds.mpr (hu i)⟩
  obtain ⟨g, hg⟩ := this.exists
  choose x hx hx' using hg
  exact ⟨g, x, hx, hsub fun i _ ↦ interior_subset (hx' i)⟩

open Submodule in
theorem span (hs : HasWindows s) {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (f : G → E)
    (hc : ∀ p : E →ₗ[ℂ] ℂ, Continuous (p ∘ f))
    (ht : ∀ g, ∃ T : Module.End ℂ E, ∀ x, T (f x) = f (g * x)) :
    span ℂ (f '' s) = span ℂ (Set.range f) := by
  obtain ⟨ι, a, -, hspan, ha⟩ := exists_linearIndependent' ℂ f
  have := ha.finite
  let := Fintype.ofFinite ι
  let e := (Module.finBasis ℂ E).equivFun
  have hef : Continuous (e ∘ f) :=
    continuous_pi fun j ↦ hc ((LinearMap.proj j).comp e.toLinearMap)
  let S := {b : ι → G | LinearIndependent ℂ (e ∘ f ∘ b)}
  have hc' : Continuous (fun b : ι → G ↦ e ∘ f ∘ b) :=
    continuous_pi fun i ↦ hef.comp (continuous_apply i)
  have ho : IsOpen S := isOpen_setOfPred_linearIndependent.preimage hc'
  have ham : a ∈ S := ha.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  obtain ⟨g, x, hx, hg⟩ := hs.simultaneous a (ho.mem_nhds ham)
  obtain ⟨T, hT⟩ := ht g
  have hix : LinearIndependent ℂ (f ∘ x) := by
    apply LinearIndependent.of_comp T
    rw [show T ∘ (f ∘ x) = f ∘ (fun i ↦ g * x i) from funext fun i ↦ hT _]
    exact LinearIndependent.of_comp e.toLinearMap hg
  apply eq_of_le_of_finrank_le (span_mono (image_subset_range _ _))
  rw [← hspan, finrank_span_eq_card ha, ← finrank_span_eq_card hix]
  apply Submodule.finrank_mono
  apply span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨_, hx i, rfl⟩

theorem dense_in_image (hs : HasWindows s) {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (f : G →ₜ* H) (K : Set H) (hK : IsCompact K)
    (hf : range f ⊆ K) : range f ⊆ closure (f '' s) := by
  obtain ⟨l, hne, hl⟩ := hs
  have hmem : K ∈ map f l :=
    eventually_map.mpr (Eventually.of_forall fun x ↦ hf (mem_range_self x))
  obtain ⟨k, -, hk⟩ := hK (le_principal_iff.mpr hmem)
  rintro _ ⟨h, rfl⟩
  rw [mem_closure_iff]
  intro U ho hu
  let V := {p : H × H | p.1⁻¹ * p.2 ∈ U}
  have hv : V ∈ 𝓝 (k, k * f h) :=
    (ho.preimage (continuous_fst.inv.mul continuous_snd)).mem_nhds
      (by simpa [V] using hu)
  obtain ⟨A, ha, B, hb, hsub⟩ := mem_nhds_prod_iff.mp hv
  have hhit : ∃ᶠ g in l, f g * f h ∈ interior B :=
    frequently_map.mp (hk.frequently ((continuous_id'.mul continuous_const).continuousAt
      (interior_mem_nhds.mpr hb)))
  obtain ⟨g₀, hg₀⟩ := hhit.exists
  have he := hl (f ⁻¹' interior B) (isOpen_interior.preimage f.continuous)
    ⟨g₀ * h, by simpa using hg₀⟩
  have hfreq : ∃ᶠ g in l, f g ∈ A := frequently_map.mp (hk.frequently ha)
  obtain ⟨g, hg, x, hx, hx'⟩ := (hfreq.and_eventually he).exists
  refine ⟨f x, ?_, x, hx, rfl⟩
  have : (f g, f (g * x)) ∈ V := hsub ⟨hg, interior_subset hx'⟩
  simpa [V] using this

end HasWindows
end OAI.NumberTheory.Langlands.SatakeEq
