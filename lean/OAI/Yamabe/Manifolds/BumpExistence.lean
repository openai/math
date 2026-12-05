module

public import OAI.Yamabe.Manifolds.PartitionOfUnity
public import OAI.Yamabe.Manifolds.Model
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

namespace OAI

/-!
# Manifolds are HasSmoothBumps

Use point bumps on the model space. Instance via `HasContDiffBump`
as on finite-dimensional spaces and Hilbert spaces.
-/

public section
open Filter Set Topology

namespace Yamabe.Manifolds

variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ∞} [RegularModel X n] [Unparameterized X] [RegularSpace X]

lemma HasSmoothBumps.manifold [HasSmoothBumps n E] : HasSmoothBumps n X where
  bump := by
    classical
    intro x s hs
    have ho := RegularModel.isOpen n x
    have hm := RegularModel.mem n x
    have hc := ho.mem_nhds hm
    obtain ⟨k, hk, hkc, hks⟩ := exists_mem_nhds_isClosed_subset (inter_mem hs hc)
    obtain ⟨v, hv, hvk⟩ :
        ∃ v ∈ 𝓝 (coord x x), coord x ⁻¹' v ∩ chartSource x ⊆ k := by
      have hb : chartInverse x ⁻¹' k ∈ 𝓝[chartImage x] (fullChart x x) :=
        ((RegularModel.smoothOn_chartInverse (n := n) x).continuousOn (fullChart x x) ⟨x, hm, rfl⟩)
          (by rw [RegularModel.leftInv n x hm]; exact hk)
      obtain ⟨u, hu, huk⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hb
      obtain ⟨i, hi, v, hv, huv⟩ := mem_nhds_prod_iff.mp hu
      refine ⟨v, hv, ?_⟩
      rintro y ⟨hy, hym⟩
      rw [← RegularModel.leftInv n x hym]
      apply huk
      refine ⟨huv ⟨?_, hy⟩, y, hym, rfl⟩
      have : (fullChart x y).1 = (fullChart x x).1 := Unparameterized.leaf y x
      rw [this]
      exact mem_of_mem_nhds hi
    obtain ⟨f, hf, hfv, hfx, hf01⟩ := HasSmoothBumps.bump (n := n) hv
    let g := (chartSource x).indicator (f ∘ coord x)
    have hsupp : tsupport g ⊆ k := by
      refine closure_minimal ?_ hkc
      intro y hy
      change (chartSource x).indicator (f ∘ coord x) y ≠ 0 at hy
      by_cases hym : y ∈ chartSource x
      · rw [indicator_of_mem hym] at hy
        exact hvk ⟨hfv (subset_closure (show coord x y ∈ Function.support f from hy)), hym⟩
      · exact (hy (indicator_of_notMem hym _)).elim
    refine ⟨g, ?_, (hsupp.trans hks).trans inter_subset_left, ?_, ?_⟩
    · intro y
      by_cases hy : y ∈ k
      · have ht := ho.mem_nhds (hks hy).2
        exact ((hf.comp_smoothOn (RegularModel.smoothOn_coord x)).smoothAt ht).congr_of_eventuallyEq
          (mem_of_superset ht fun _ hz => indicator_of_mem hz _)
      · have : y ∉ tsupport g := fun h => hy (hsupp h)
        exact smoothAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp this)
    · filter_upwards [hc, ((RegularModel.smoothOn_coord (n := n) x).smoothAt hc).continuousAt.eventually hfx]
        with y hy he
      exact (indicator_of_mem hy _).trans he
    · intro y
      unfold g
      by_cases hy : y ∈ chartSource x
      · rw [indicator_of_mem hy]
        exact hf01 _
      · rw [indicator_of_notMem hy]
        exact ⟨le_rfl, zero_le_one⟩

instance (priority := 20) HasSmoothBumps.instManifold [HasContDiffBump E] : HasSmoothBumps n X :=
  HasSmoothBumps.manifold (E := E)

end Yamabe.Manifolds

end

end OAI
