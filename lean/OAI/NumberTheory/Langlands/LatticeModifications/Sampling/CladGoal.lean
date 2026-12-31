module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Clad
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ScoreTune
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TubeAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Tune.MixExtend
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CollarRed
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Rep

/-! # Aligning with goals from integral rational families -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open Wall Scene AG Space Filter UFrame _root_.CategoryTheory _root_.Topology
open scoped Ultra Pallet

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}
    {I : Type} {U : UFrame I} (T : TwoStage F U)
    {A : R.Alg} (b : Badge S A)

attribute [local instance] perfAO

def objective (f : A ⟶ F.ring) : (residual S F).Tune F.osc :=
  (b.map f).score.tune

lemma objective_data (f : A ⟶ F.ring) :
    (objective b f).toFramed.pilot.data = (S.atlas _).map f b.data := by
  apply S.full_bijective.1
  rw [Framed.pilot_full]
  rfl

lemma objective_badge (f : A ⟶ F.ring) :
    (objective b f).toFramed.pilot.badge = (b.map f).map F.red := by
  apply Badge.score_injective
  rw [Framed.pilot_score,objective,Shape.Score.residue_tune]
  exact (Badge.score_map (b.map f) F.red).symm


lemma clad_objective (f : I → (A ⟶ F.ring)) :
    Clad T (fun i => (objective b (f i)).toFramed) (b.map (T.stub f)) where
  data := by
    rw [foam,Badge.map_data,TwoStage.stub,(S.atlas _).map_comp (family f)]
    refine congrArg _ ?_
    refine raw_ext fun i => ?_
    rw [rawPack_proj,← (S.atlas _).map_comp,family_proj,objective_data]
  fine := by
    refine ⟨(b.map (family f)).map (powerMap F.red),fun i => ?_,?_⟩
    · rw [←Badge.map_comp,powerMap,family_proj,Badge.map_comp,
        ←Badge.map_comp b,family_proj,objective_badge]
    rw [←Badge.map_comp,ult_lace T,Badge.map_comp,
      ←Badge.map_comp b]
    rfl


lemma denom_objective [PerfectRing A R.p]
    (U : UFrame I) (C : Scene S F) (f : I → (A ⟶ F.ring)) :
    ∃ d : ℤ, ∀ᶠ δ in 𝓝[>] (0 : ℝ), (residual S F).TagsNear C δ ∧
      ∀ᶠ i in U.f, (objective b (f i)).Denom δ d := by
  have h : ∀ᶠ d in atTop, ∀ j, (b.score.close j).Bounded d := eventually_all.mpr fun j => by
    obtain ⟨e,k⟩ := (b.score.close j).exists_bounded
    exact (eventually_ge_atTop e).mono fun _ => k.weaken
  obtain ⟨j,_⟩ := (eventually_true (f := U.f)).exists
  obtain ⟨d,k,m⟩ := (h.and ((objective b (f j)).eventually_denom 1)).exists
  refine ⟨d, ?_⟩
  filter_upwards [C.eventually_tagsNear_residual,
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one)] with δ ht hδ
  refine ⟨ht.symm,.of_forall fun i => ?_⟩
  have g (s) : ((b.map (f i)).score.close s).Bounded d := by
    rw [Badge.score_map,Shape.Score.close_map]
    exact (k s).map _
  refine ⟨(m.weaken_debt hδ le_rfl).tag,fun s _ _ _ => ⟨_,(g s).1 _ _ _,rfl⟩,
    fun s _ _ _ => ?_⟩
  rw [objective,Shape.Score.close_tune,← map_inv]
  exact ⟨_,(g s).2 _ _ _,rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
