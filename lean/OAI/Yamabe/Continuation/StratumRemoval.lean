module

public import OAI.Yamabe.Continuation.StratumExtension
public import OAI.Yamabe.Cohomology.ThomClass
import OAI.Yamabe.Cohomology.PoincareDuality
import OAI.Yamabe.Cohomology.CompactSupports
import OAI.Yamabe.Cohomology.DimensionVanishing
import OAI.Yamabe.Continuation.CompactDetection
import Mathlib.Topology.GDelta.MetrizableSpace

namespace OAI

/-!
# Removing a regular stratum by stabilization

Main theorem `InductionData.remove_stratum`. Given a compactly supported cocycle *a* on a non-top
regular stratum *M* at an admissible stage, choose a move making the Gysin image
of *a* vanish in compactly supported cohomology of the enlarged regular stratum
*M'*. Here the cocycle is of the degree equal to the number of parameters.
The theorem is stated flexibly with the Gysin image represented as the cup of
any suitable extension with the pullback of the Thom cocycle of the new parameter
origin (the extension can be chosen **after** choosing the move).

In the nontrivial case (warm stratum, grade *n* nonnegative), choose the move by
dualizing *a* (pair via trace), then transporting the dual class first to a compact
neighborhood of the support and then to the configuration space *Z*. There
degree *n* cohomology vanishes, and already on some compact subset *L* of *Z*
this dual class dies (`detect`). Choose a move lifting *L* to *M'* compatibly.
Then the original dual class transported from *M* to *M'* also dies. But this is
the class dual to the Gysin image we're interested in, by trace compatibility.
By nondegeneracy of the trace pairing the Gysin image vanishes.

This duality argument is implemented directly at cochain level, using
Alexander-Spanier cochains throughout (no need for comparison to homology).
-/

namespace Yamabe.Continuation.StratumInduction
open Set Topology TopologicalSpace Cohomology.AlexanderSpanier Fredholm

namespace StratumRemoval

section Pair

variable {X : Type} [TopologicalSpace X] {d : ℤ}

private theorem weaklyLocallyCompactSpace_of_traceAtlas (t : TraceAtlas d X) : WeaklyLocallyCompactSpace X where
  exists_compact_mem_nhds x := by
    obtain ⟨E, _, _, _, -, f, U, hU, hx, hf⟩ := t.locDim x
    have : LocallyCompactSpace U := hf.locallyCompactSpace
    obtain ⟨K, hc, h⟩ := exists_compact_mem_nhds (⟨x, hx⟩ : U)
    exact ⟨_, hc.image continuous_subtype_val, hU.isOpenMap_subtype_val.image_mem_nhds h⟩

/-- Cup then trace, factored through a compactum. -/
private theorem pair [MetrizableSpace X] (t : TraceAtlas d X) (a : cochainComplex X)
    (hc : IsCompact (supp a)) (hz : (cochainComplex X).d a = 0) :
    ∃ K : Type, ∃ _ : TopologicalSpace K, CompactSpace K ∧
    ∃ (j : C(K, X)) (ℓ : cochainComplex K →ₗ[ℚ] ℚ), (∀ b, ℓ ((cochainComplex K).d b) = 0) ∧
      ∀ b, ℓ (cochainComplex.pull j b) = t.trace (b * a) := by
  have := weaklyLocallyCompactSpace_of_traceAtlas t
  obtain ⟨K, hK, ha, -⟩ := exists_compact_between hc isOpen_univ (subset_univ _)
  let j : C(K, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hs := cochainComplex.pull_surjective j Subtype.val_injective
  obtain ⟨e, he⟩ := (cochainComplex.pull j).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hs)
  let ℓ := t.trace ∘ₗ LinearMap.mulRight ℚ a ∘ₗ e
  have hℓ (b : cochainComplex X) : ℓ (cochainComplex.pull j b) = t.trace (b * a) := by
    suffices e (cochainComplex.pull j b) * a = b * a from congrArg t.trace this
    apply cochainComplex.mul_congr_left
    intro x hx
    let y : K := ⟨x, interior_subset (ha hx)⟩
    have hmap : Filter.map j (𝓝 y) = 𝓝 (j y) :=
      (map_nhds_subtype_val y).trans
        (nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp (ha hx)))
    apply GermEq.of_pull (f := j) (y := y)
      (fun _ hh => hmap ▸ Filter.image_mem_map hh)
    have hr (b : cochainComplex K) : cochainComplex.pull j (e b) = b := LinearMap.congr_fun he b
    rw [hr]
    exact .refl
  refine ⟨K, inferInstance, isCompact_iff_compactSpace.mp hK, j, ℓ, ?_, hℓ⟩
  intro b
  obtain ⟨c, rfl⟩ := hs b
  rw [cochainComplex.d_pull, hℓ]
  have h : (cochainComplex X).d c * a = (cochainComplex X).d (c * a) := by rw [cochainComplex.d_mul, hz, mul_zero, add_zero]
  rw [h]
  exact t.tr_d (compactSupport.mul_left hc c)

/-- Choose a compactum to lift so all the pairings will vanish. -/
private theorem select [MetrizableSpace X] (t : TraceAtlas d X) (a : cochainComplex X)
    (hc : IsCompact (supp a)) (hz : (cochainComplex X).d a = 0)
    {Z : Type} [TopologicalSpace Z] [MetrizableSpace Z]
    [StronglyLocallyContractibleSpace Z] (n : ℤ) (h : (cochainComplex Z).Vanishes n) (f : C(X, Z)) :
    ∃ L : Set Z, IsCompact L ∧
      ∀ {Y : Type} [TopologicalSpace Y] (i : C(X, Y)) (g : C(L, Y)),
        (∀ x hx, g ⟨f x, hx⟩ = i x) →
        ∀ b : cochainComplex Y, (cochainComplex Y).HasDegree n b → (cochainComplex Y).d b = 0 →
          t.trace (cochainComplex.pull i b * a) = 0 := by
  obtain ⟨K, _, _, j, ℓ, hd, hℓ⟩ := pair t a hc hz
  obtain ⟨L, hL, hf, h0⟩ := detect n h (f.comp j) ℓ hd
  refine ⟨L, hL, ?_⟩
  intro Y _ i g hg b hbp hbz
  let r : C(K, L) := ⟨fun k ↦ ⟨f (j k), hf k⟩, (f.comp j).continuous.subtype_mk _⟩
  have hcomp : g.comp r = i.comp j := ContinuousMap.ext fun k => hg _ (hf k)
  rw [← hℓ, ← cochainComplex.pull_comp, ← hcomp, cochainComplex.pull_comp]
  exact h0 _ (hbp.A_pull g) (by rw [cochainComplex.d_pull, hbz, map_zero])

end Pair

variable {gr : ℕ → ℤ} {s t : StratifiedSpace gr}

/-- Insertion of the old stage, as continuous map on regular strata. -/
@[expose] public def iMap (m : Stabilization s t) (k : ℕ) : C(s.regularStratum k, t.regularStratum k) :=
  ⟨m.inc k, (m.embedding.continuous.comp continuous_subtype_val).subtype_mk _⟩

private theorem injective (m : Stabilization s t) (k : ℕ) : Function.Injective (iMap m k) :=
  fun _ _ h => Subtype.ext (m.embedding.injective (congrArg Subtype.val h))

/-- Added parameters, as continuous map on a regular stratum. -/
@[expose] public def fMap (m : Stabilization s t) (k : ℕ) : C(t.regularStratum k, m.E) :=
  ⟨fun x => m.f x.val, m.continuous.comp continuous_subtype_val⟩

private theorem select_move (G : InductionData) (s : StratifiedSpace G.grading) (hs : G.admissible s)
    (k : ℕ) (hk : k ≠ 0) (a : cochainComplex (s.regularStratum k))
    (hc : IsCompact (supp a)) (hz : (cochainComplex (s.regularStratum k)).d a = 0) :
    ∃ (t : StratifiedSpace G.grading) (_ : G.admissible t) (m : Stabilization s t),
      ∀ (hw : 0 ≤ G.grading k) (b : cochainComplex (t.regularStratum k)), (cochainComplex (t.regularStratum k)).HasDegree (G.grading k) b →
        (cochainComplex (t.regularStratum k)).d b = 0 →
        (s.atlas k hw).trace (cochainComplex.pull (iMap m k) b * a) = 0 := by
  by_cases hw : 0 ≤ G.grading k
  · have : MetrizableSpace (s.regularStratum k) := IsEmbedding.subtypeVal.metrizableSpace
    obtain ⟨Z, _, f, _, _, h, hf, hl⟩ := G.lift s hs k hk hw
    obtain ⟨L, hL, h0⟩ := select (s.atlas k hw) a hc hz (G.grading k) h ⟨f, hf⟩
    obtain ⟨t, ht, m, g, hg, he⟩ := hl L hL
    exact ⟨t, ht, m, fun _ => h0 (iMap m k) ⟨g, hg⟩ he⟩
  · obtain ⟨t, ht, m, -⟩ := G.stabilize s hs k ∅ (by simp) isCompact_empty
    exact ⟨t, ht, m, fun h => (hw h).elim⟩

end StratumRemoval

open StratumRemoval

/-- Stabilize so the Gysin image of `a` (formed using any suitable extension `b`)
will be exact in compactly supported cohomology. -/
public theorem InductionData.remove_stratum (G : InductionData) (s : StratifiedSpace G.grading)
    (hs : G.admissible s)
    (k : ℕ) (hk : k ≠ 0) (a : cochainComplex (s.regularStratum k))
    (hc : IsCompact (supp a)) (hz : (cochainComplex (s.regularStratum k)).d a = 0) :
    ∃ (t : StratifiedSpace G.grading) (_ : G.admissible t) (m : Stabilization s t),
      ∀ b : cochainComplex (t.regularStratum k), (cochainComplex (t.regularStratum k)).HasDegree s.n b →
        cochainComplex.pull (iMap m k) b = a →
        Disjoint (supp ((cochainComplex (t.regularStratum k)).d b)) ((fMap m k) ⁻¹' {0}) →
        IsCompact (supp b ∩ (fMap m k) ⁻¹' {0}) →
        supp b ∩ (fMap m k) ⁻¹' {0} ⊆ range (iMap m k) →
        ∃ c : cochainComplex (t.regularStratum k), IsCompact (supp c) ∧
          (cochainComplex (t.regularStratum k)).d c = b * cochainComplex.pull (fMap m k) (thom m.o 0) := by
  obtain ⟨t, ht, m, hm⟩ := select_move G s hs k hk a hc hz
  refine ⟨t, ht, m, ?_⟩
  intro b hbp he hd hb hr
  have : MetrizableSpace (s.regularStratum k) := IsEmbedding.subtypeVal.metrizableSpace
  have : MetrizableSpace (t.regularStratum k) := IsEmbedding.subtypeVal.metrizableSpace

  -- The cup product is compactly supported and closed.
  let T := cochainComplex.pull (fMap m k) (thom m.o 0)
  have hsT : supp T ⊆ (fMap m k) ⁻¹' {0} :=
    (supp_pull ..).trans (preimage_mono (supp_thom ..))
  have hp : (cochainComplex (t.regularStratum k)).HasDegree t.n (b * T) := by
    rw [m.shift]
    exact hbp.mul ((is_thom ..).A_pull _)
  have hcp : IsCompact (supp (b * T)) :=
    compactSupport.of_subset hb ((supp_mul b T).trans (inter_subset_inter_right _ hsT))
  have hclosed : (cochainComplex (t.regularStratum k)).d (b * T) = 0 := by
    have hdT : (cochainComplex (t.regularStratum k)).d T = 0 := by
      unfold T
      rw [cochainComplex.d_pull, d_thom, map_zero]
    rw [cochainComplex.d_mul, hdT, mul_zero, add_zero, ← supp_eq_empty]
    exact subset_empty_iff.mp ((supp_mul _ T).trans (hd.mono_right hsT).inter_eq.subset)

  by_cases hw : 0 ≤ G.grading k
  · -- PD reduces to a trace test. Gysin evaluates it; selection kills it.
    apply (t.atlas k hw).pd hp hcp hclosed
    intro y hyp hy
    rw [t.dim_eq, add_sub_cancel_right] at hyp
    have hsub : supp (y * b) ∩ (fMap m k) ⁻¹' {0} ⊆ supp b ∩ (fMap m k) ⁻¹' {0} :=
      inter_subset_inter_left _ (supp_mul_right y b)
    rw [← mul_assoc]
    refine ((s.atlas k hw).tr_gysin _ (iMap m k) _ _ (m.product k hw)
      (injective m k) _ ?_ ?_ (hsub.trans hr)).trans ?_
    · rw [cochainComplex.d_mul, hy, zero_mul, zero_add]
      exact hd.mono_left (supp_mul_right ..)
    · exact hb.of_isClosed_subset ((isClosed_supp _).inter
        (isClosed_singleton.preimage (fMap m k).continuous)) hsub
    · rw [map_mul, he]
      exact hm hw y hyp hy
  · -- No orientation needed: degree above dimension.
    have hlt : t.dim k < t.n := by rw [t.dim_eq]; omega
    exact (t.local_dimension k).vanish t.n hlt _ hcp hp hclosed

end Yamabe.Continuation.StratumInduction

end OAI
