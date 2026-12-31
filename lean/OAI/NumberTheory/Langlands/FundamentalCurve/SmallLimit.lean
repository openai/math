module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Algebra.Group.Shrink
import Mathlib.Topology.Instances.Shrink
import Mathlib.Logic.Small.Basic
import Mathlib.Topology.Algebra.Group.Subgroup

/-!
# Small compact-group inverse limit from observations

A helper lemma for Paper 2, §7.4. Our inverse system will run over *all*
small compact Lie levels, so its index lives in the next universe.
We get a small inverse limit (and surjective projections) because we
have compatible displacements on a common small domain. Compatibility
only holds along a filter. Each point of the limit arises by taking
simultaneous limits of these observations. This avoids choosing a set
of isomorphism class representatives.
-/

open Filter Topology Function

namespace OAI.NumberTheory.Langlands.FundamentalCurve

variable {I : Type*} [Preorder I] {G : I → Type*}
  [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]

/-- The (potentially large) limit. -/
private def bigLimit (φ : ∀ {i j}, i ≤ j → G j →ₜ* G i) : Subgroup (∀ i, G i) where
  carrier := {x | ∀ i j (hij : i ≤ j), φ hij (x j) = x i}
  mul_mem' hx hy i j hij := (map_mul _ _ _).trans (congrArg₂ _ (hx i j hij) (hy i j hij))
  one_mem' _ _ _ := map_one _
  inv_mem' hx i j hij := (map_inv _ _).trans (congrArg _ (hx i j hij))

universe u

variable {α : Type u} [Nonempty α]
variable [∀ i, T2Space (G i)]
variable (φ : ∀ {i j}, i ≤ j → G j →ₜ* G i)
  (l : Filter α) (f : ∀ i, α → G i)
  (hp : ∀ i x, (l ⊓ comap (f i) (𝓝 x)).NeBot)
  (hc : ∀ i j (hij : i ≤ j), ((φ hij) ∘ f j) =ᶠ[l] f i)
include hp hc

private theorem small_bigLimit [IsDirectedOrder I] :
    Small.{u} (bigLimit φ) := by
  let F (x : bigLimit φ) (i : I) := l ⊓ comap (f i) (𝓝 (x.1 i))
  have hF (x) : (⨅ i, F x i).NeBot := by
    refine iInf_neBot_of_directed ?_ (fun _ => hp ..)
    refine Antitone.directed_ge ?_
    intro i j hij
    have hj : Tendsto (f j) (F x j) (𝓝 (x.1 j)) := tendsto_iff_comap.mpr inf_le_right
    have hi := ((map_continuous (φ hij)).tendsto _).comp hj
    rw [x.2 i j hij] at hi
    exact le_inf inf_le_left <|
      tendsto_iff_comap.mp (hi.congr' ((hc i j hij).filter_mono inf_le_left))
  have lim (x) (i) : Tendsto (f i) (⨅ j, F x j) (𝓝 (x.1 i)) :=
    tendsto_iff_comap.mpr ((iInf_le _ i).trans inf_le_right)
  refine small_of_injective (f := fun x => ⨅ i, F x i) ?_
  intro x y h
  exact Subtype.ext <| funext fun i => tendsto_nhds_unique (lim x i) ((lim y i).mono_left h.le)

variable [∀ i, CompactSpace (G i)]

omit [Nonempty α] in
private theorem bigLimit_surj (k) (x : G k) :
    ∃ y : bigLimit φ, y.1 k = x := by
  have := hp k x
  let u := Ultrafilter.of (l ⊓ comap (f k) (𝓝 x))
  have hl : ↑u ≤ l := (Ultrafilter.of_le _).trans inf_le_left
  have hk : Tendsto (f k) u (𝓝 x) :=
    tendsto_iff_comap.mpr ((Ultrafilter.of_le _).trans inf_le_right)
  let y (i) := (u.map (f i)).lim
  have hy (i) : Tendsto (f i) u (𝓝 (y i)) := (u.map _).le_nhds_lim
  refine ⟨⟨y, ?_⟩, tendsto_nhds_unique (hy k) hk⟩
  intro i j hij
  exact tendsto_nhds_unique ((((φ hij).continuous.tendsto _).comp (hy j)).congr'
    ((hc i j hij).filter_mono hl)) (hy i)

/-- Given observations from a common space such that
* every coordinate value can be approximated along our filter `l`, and
* every transition respects the observations `l`-eventually,

there is a small compact Hausdorff group with compatible surjective projections
jointly separating points. (This already characterizes an inverse limit.)
No hypothesis about composition of transitions is needed: it is forced. -/
public theorem exists_small_limit [∀ i, IsTopologicalGroup (G i)]
    [IsDirectedOrder I] :
    ∃ (K : Type u) (_ : Group K) (_ : TopologicalSpace K),
      IsTopologicalGroup K ∧ CompactSpace K ∧ T2Space K ∧
      ∃ π : ∀ i, K →ₜ* G i,
        (∀ i, Surjective (π i)) ∧
        (∀ x i j (hij : i ≤ j), φ hij (π j x) = π i x) ∧
        (∀ x y, (∀ i, π i x = π i y) → x = y) := by
  have hclosed : IsClosed (bigLimit φ : Set (∀ i, G i)) := by
    change IsClosed {x : ∀ i, G i | ∀ i j (hij : i ≤ j), φ hij (x j) = x i}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun hij =>
      isClosed_eq ((φ hij).continuous.comp (continuous_apply _)) (continuous_apply _)
  have : CompactSpace (bigLimit φ) := isCompact_iff_compactSpace.mp hclosed.isCompact
  have := small_bigLimit φ l f hp hc
  let e := (Shrink.homeomorph.{u} (bigLimit φ)).symm
  let m := (equivShrink.{u} (bigLimit φ)).symm.mulEquiv
  let π (i) : Shrink.{u} (bigLimit φ) →ₜ* G i :=
    ⟨(Pi.evalMonoidHom G i).comp ((bigLimit φ).subtype.comp m.toMonoidHom),
     (continuous_apply i).comp (continuous_subtype_val.comp e.continuous)⟩
  refine ⟨_, _, _, IsInducing.isTopologicalGroup m e.isInducing, e.symm.compactSpace,
    e.isEmbedding.t2Space, π, ?_, fun x => (e x).2, ?_⟩
  · intro i z
    obtain ⟨y, hy⟩ := bigLimit_surj φ l f hp hc i z
    obtain ⟨x, rfl⟩ := e.surjective y
    exact ⟨x, hy⟩
  · intro x y h
    exact e.injective (Subtype.ext (funext h))

end OAI.NumberTheory.Langlands.FundamentalCurve
