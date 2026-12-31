module

public import OAI.NumberTheory.Langlands.RankPP.Ranked
public import OAI.NumberTheory.Langlands.PPHom
import OAI.NumberTheory.Langlands.RankPP.RankLip
import OAI.NumberTheory.Langlands.RankedLimit
import Mathlib.Topology.UniformSpace.UniformEmbedding
import Mathlib.Tactic.Choose
import Mathlib.Topology.MetricSpace.Isometry

/-!
Extension of a scaling PP homomorphism from a dense subsystem.
-/

public section

namespace OAI.NumberTheory.Langlands.RawPP.Hom

variable {C : Ac} {S T V : RankPP C} {r : ℝ}

theorem dist_app_of_scaling {f : S.Hom T}
    (hf : ∀ ⦃X⦄ (p : S.pred X), T.len (f p) = r * S.len p)
    {X} (p q : S.pred X) :
    dist (f p) (f q) = r * dist p q := by
  rw [T.dist_eq, S.dist_eq]
  unfold Length.dist
  rw [← f.app_sup, ← f.app_inf, hf, hf, mul_sub]

theorem extend_dense [V.Complete]
    {i : S.Hom T} (hi : ∀ ⦃X⦄ (p : S.pred X), T.len (i p) = S.len p)
    (hd : ∀ X, DenseRange (i.app (X := X)))
    {f : S.Hom V} (hr : 0 ≤ r)
    (hf : ∀ ⦃X⦄ (p : S.pred X), V.len (f p) = r * S.len p) :
    ∃ g : T.Hom V, (∀ ⦃X⦄ (p : T.pred X), V.len (g p) = r * T.len p) ∧
      ∀ ⦃X⦄ (p : S.pred X), g (i p) = f p := by
  have step X : ∃ g : T.pred X → V.pred X, Continuous g ∧ ∀ p, g (i p) = f p := by
    have hi' : Isometry (i.app (X := X)) := by
      refine Isometry.of_dist_eq fun p q => ?_
      rw [dist_app_of_scaling (r := 1) (by simpa only [one_mul] using hi), one_mul]
    have hf' : LipschitzWith ⟨r, hr⟩ (f.app (X := X)) :=
      .of_dist_le_mul fun p q => (dist_app_of_scaling hf p q).le
    have ui := hi'.isUniformInducing
    have uf := hf'.uniformContinuous
    exact ⟨_, (uniformContinuous_uniformly_extend ui (hd X) uf).continuous,
      uniformly_extend_of_ind ui (hd X) uf⟩
  choose g cg hg using step
  have scale ⦃X⦄ (p : T.pred X) : V.len (g X p) = r * T.len p := by
    refine (hd X).induction_on p ?_ (fun a => ?_)
    · exact isClosed_eq (continuous_rk.comp (cg X)) (continuous_const.mul continuous_rk)
    · rw [hg, hi, hf]
  let := fun X => RankMetric.topologicalLattice (T.pred X)
  let := fun X => RankMetric.topologicalLattice (V.pred X)
  refine ⟨⟨@g, ?_, ?_, ?_, ?_, ?_, ?_⟩, scale, hg⟩
  · intro X
    rw [← i.app_top, hg, f.app_top]
  · intro X
    rw [← i.app_bot, hg, f.app_bot]
  · intro X
    refine (hd X).induction_on₂ ?_ (fun a b => ?_)
    · exact isClosed_eq ((cg X).comp continuous_sup)
        (((cg X).comp continuous_fst).sup ((cg X).comp continuous_snd))
    · rw [← i.app_sup, hg, hg, hg, f.app_sup]
  · intro X
    refine (hd X).induction_on₂ ?_ (fun a b => ?_)
    · exact isClosed_eq ((cg X).comp continuous_inf)
        (((cg X).comp continuous_fst).inf ((cg X).comp continuous_snd))
    · rw [← i.app_inf, hg, hg, hg, f.app_inf]
  · intro X Y a p
    refine (hd X).induction_on p ?_ (fun x => ?_)
    · exact isClosed_eq ((cg Y).comp (T.continuous_map a)) ((V.continuous_map a).comp (cg X))
    · rw [← i.app_map, hg, hg, f.app_map]
  · intro X Y a p
    refine (hd Y).induction_on p ?_ (fun x => ?_)
    · exact isClosed_eq ((cg X).comp (T.continuous_pre a)) ((V.continuous_pre a).comp (cg Y))
    · rw [← i.app_pre, hg, hg, f.app_pre]

end OAI.NumberTheory.Langlands.RawPP.Hom
