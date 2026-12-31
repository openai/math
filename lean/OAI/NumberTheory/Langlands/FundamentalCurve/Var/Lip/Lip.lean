module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Local Lipschitz helpers
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open Filter Topology

namespace Lip
variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
  [PseudoMetricSpace Z] {s : Set X} {t : Set Y} {f g : X → Y}

theorem const (y : Y) : LocallyLipschitzOn s (fun _ => y) :=
  (LocallyLipschitz.const _).locallyLipschitzOn

theorem congr (hf : LocallyLipschitzOn s f) (h : Set.EqOn f g s) :
    LocallyLipschitzOn s g := by
  apply locallyLipschitzOn_iff_restrict.mpr
  rw [← show s.domRestrict f = s.domRestrict g from funext fun x => h x.property]
  exact hf.restrict

theorem comp {g : Y → Z} (hg : LocallyLipschitzOn t g) (hf : LocallyLipschitzOn s f)
    (h : Set.MapsTo f s t) : LocallyLipschitzOn s (fun x => g (f x)) := by
  intro x hx
  obtain ⟨K, u, hu, fg⟩ := hg (h hx)
  obtain ⟨L, v, hv, ff⟩ := hf hx
  have hit : f ⁻¹' u ∈ 𝓝[s] x := (hf.continuousOn x hx).tendsto_nhdsWithin h hu
  exact ⟨K*L, _, inter_mem hv hit, fg.comp (ff.mono Set.inter_subset_left) (fun _ hu => hu.2)⟩

theorem prod {g : X → Z} (hf : LocallyLipschitzOn s f) (hg : LocallyLipschitzOn s g) :
    LocallyLipschitzOn s (fun x => (f x, g x)) :=
  locallyLipschitzOn_iff_restrict.mpr (hf.restrict.prodMk hg.restrict)

theorem smooth {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F]
    {h : E → F} {v : Set E} (hh : ∀ x ∈ v, ContDiffAt ℝ 1 h x) :
    LocallyLipschitzOn v h := by
  intro x hx
  obtain ⟨K, u, hu, k⟩ := (hh x hx).exists_lipschitzOnWith
  exact ⟨K, u, mem_nhdsWithin_of_mem_nhds hu, k⟩

theorem mul {f g : X → ℝ} (hf : LocallyLipschitzOn s f) (hg : LocallyLipschitzOn s g) :
    LocallyLipschitzOn s (fun x => f x * g x) :=
  comp (smooth (h := fun x : ℝ × ℝ => x.1 * x.2) (by intros; fun_prop)) (prod hf hg)
    (Set.mapsTo_univ ..)

theorem div {f g : X → ℝ} (hf : LocallyLipschitzOn s f) (hg : LocallyLipschitzOn s g)
    (h : ∀ x ∈ s, g x ≠ 0) :
    LocallyLipschitzOn s (fun x => f x / g x) := by
  refine comp (smooth (v := {x | x.2 ≠ 0}) (h := fun x : ℝ × ℝ => x.1 / x.2) ?_) (prod hf hg) h
  exact fun _ hx => contDiffAt_fst.div contDiffAt_snd hx

end Lip
end OAI.NumberTheory.Langlands.FundamentalCurve.Var

