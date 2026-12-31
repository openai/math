module

public import OAI.NumberTheory.Langlands.WireSys.Loader
import OAI.NumberTheory.Langlands.WireSys.Continuity
import OAI.NumberTheory.Langlands.RankPP.RankLip
import OAI.NumberTheory.Langlands.WireSys.Estimates
import OAI.NumberTheory.Langlands.RankedLimit
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Extension from a dense set of wires
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.Loader

open scoped Ac

variable {C : Ac} [Tensor C] {S T U : WireSys C} {X Y Z H K : C}

theorem uniform (L : S.Loader T H) : UniformContinuous (L.cut (X := X)) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨_, T.mass_nonneg H⟩)
    (fun _ _ => (L.distance ..).le)).uniformContinuous

theorem extend [U.Complete] (e : S.Emb T) (he : ∀ X, DenseRange (e.app (X := X)))
    (L : S.Loader U H) :
    ∃ F : T.Loader U H, ∀ {X} (p : S.pred X), F.cut (e p) = L.cut p := by
  -- As for embeddings, Dense
  have hu (X : C) := (e.isometry (X := X)).isUniformInducing
  let g (X : C) := ((hu X).isDenseInducing (he X)).extend L.cut
  have hc (X : C) : Continuous (g X) :=
    (uniformContinuous_uniformly_extend (hu X) (he X) L.uniform).continuous
  have hg {X} (p : S.pred X) : g X (e p) = L.cut p :=
    uniformly_extend_of_ind (hu X) (he X) L.uniform p
  let W (X : C) := RankMetric.topologicalLattice (T.pred X)
  let V (X : C) := RankMetric.topologicalLattice (U.pred X)
  refine ⟨⟨fun {X} => g X, fun X => (L.mass X).trans (e.mass_eq X), ?_, ?_, ?_, ?_⟩, hg⟩
  · intro X p
    refine (he X).induction_on p (isClosed_eq (continuous_rk.comp (hc X))
      (continuous_const.mul continuous_rk)) ?_
    intro a
    rw [hg, L.rank, e.rk_app]
  · intro X p q
    refine (he X).induction_on₂ (isClosed_eq ((hc X).comp continuous_inf)
      (((hc X).comp continuous_fst).inf ((hc X).comp continuous_snd))) ?_ p q
    intro a b
    rw [← e.app_inf, hg, hg, hg, L.inf]
  · intro Y X i p
    refine (he X).induction_on p (isClosed_eq ((hc _).comp (T.continuous_pre i))
      ((U.continuous_pre _).comp (hc X))) ?_
    intro a
    rw [← e.app_pre, hg, hg, L.pre]
  · intro X i p
    refine (he X).induction_on p (isClosed_eq ((hc _).comp (T.continuous_cyl i))
      (((U.continuous_map (tAssoc H X i).hom).comp (U.continuous_cyl i)).comp (hc X))) ?_
    intro a
    rw [← e.app_cyl, hg, hg, L.cyl]

end OAI.NumberTheory.Langlands.WireSys.Loader
