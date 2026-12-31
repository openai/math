module

public import OAI.NumberTheory.Langlands.SplitFinite
public import OAI.NumberTheory.Langlands.LayoutScore
public import OAI.Combinatorics.Langlands.Pi
public import OAI.NumberTheory.Langlands.ScoreSpace
import OAI.NumberTheory.Langlands.Split.SplitLength
import OAI.NumberTheory.Langlands.PiScoreSpace
import OAI.NumberTheory.Langlands.RankHomGrid
import OAI.NumberTheory.Langlands.RankLipScore
import OAI.NumberTheory.Langlands.Score.Crossing

/-!
# Geometry of split flags
-/

@[expose] public section

noncomputable section

/-!
## Rank homomorphism assembles block tuples
-/

namespace OAI.NumberTheory.Langlands

open Combinatorics.Langlands

open scoped Ac

variable {C : Ac} [Abel C] {X Y Z W : C} {ι κ : Type*}

namespace Sb

theorem push_incl_le (A : Sb X) (U : Sb A.obj) : A.incl.push U ≤ A :=
  (A.incl.push_le_range _).trans A.range_incl.le

theorem push_pull_incl (A U : Sb X) : A.incl.push (A.incl.pull U) = U ⊓ A := by
  rw [Mor.push_pull, range_incl]

theorem pull_incl_eq_iff (A U V : Sb X) :
    A.incl.pull U = A.incl.pull V ↔ U ⊓ A = V ⊓ A := by
  rw [← push_pull_incl, ← push_pull_incl, A.incl_monic.push_injective.eq_iff]

theorem rk_pull_incl [Measured C] (A U : Sb X) : rk (A.incl.pull U) = rk (U ⊓ A) := by
  rw [← push_pull_incl, rk_eq, rk_eq, Length.sb_push_monic _ A.incl_monic]

end Sb

namespace Split

variable [Finite ι] (S : Split X ι) (U V : ∀ i, Sb (S.block i).obj)

def join : Sb X := S.mix fun i => (S.block i).incl.push (U i)

theorem stable_join : S.Stable (S.join U) := S.stable_mix _

theorem join_inf_block (i) : S.join U ⊓ S.block i = (S.block i).incl.push (U i) :=
  (S.mix_inf_block _ i).trans (inf_eq_left.mpr ((S.block i).push_incl_le _))

@[simp] theorem pull_join (i) : (S.block i).incl.pull (S.join U) = U i := by
  apply (S.block i).incl_monic.push_injective
  rw [Sb.push_pull_incl, join_inf_block]

theorem join_pull (A : ι → Sb X) :
    S.join (fun i => (S.block i).incl.pull (A i)) = S.mix A := by
  refine (S.stable_join _).eq_of_block (S.stable_mix A) fun i => ?_
  rw [join_inf_block, Sb.push_pull_incl, mix_inf_block]

theorem Stable.join_pull {S : Split X ι} {A : Sb X} (ha : S.Stable A) :
    S.join (fun i => (S.block i).incl.pull A) = A :=
  (S.join_pull (fun _ => A)).trans ha.mix_const

theorem gc_join : GaloisConnection S.join (fun A i => (S.block i).incl.pull A) := by
  intro U A
  change _ ↔ ∀ i, U i ≤ _
  rw [join, mix_le_iff]
  exact forall_congr' fun i => by
    rw [inf_eq_left.mpr ((S.block i).push_incl_le _), Mor.push_le_iff]

@[simp] theorem join_top : S.join ⊤ = ⊤ := by
  exact (congrArg S.join (funext fun i => ((S.block i).incl.pull_top).symm)).trans
    S.stable_top.join_pull

@[simp] theorem join_bot : S.join ⊥ = ⊥ := S.gc_join.l_bot

theorem join_inf : S.join (U ⊓ V) = S.join U ⊓ S.join V := by
  rw [join, join, join, ← mix_inf]
  exact congrArg _ (funext fun i => (S.block i).incl_monic.push_inf _ _)

theorem join_sup : S.join (U ⊔ V) = S.join U ⊔ S.join V := S.gc_join.l_sup

variable [Measured C]

theorem rk_join : rk (S.join U) = rk U := by
  let := Fintype.ofFinite ι
  rw [rk_pi, Sb.rk_eq, (S.stable_join U).len_eq]
  exact Finset.sum_congr rfl fun i _ => by
    rw [join_inf_block, Sb.rk_eq, Length.sb_push_monic _ (S.block i).incl_monic]

def joinHom : RankHom (∀ i, Sb (S.block i).obj) (Sb X) where
  toFun := S.join
  map_bot' := S.join_bot
  map_top' := S.join_top
  map_inf' := S.join_inf
  map_sup' := S.join_sup
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' _ := by rw [rk_join, one_mul]

@[simp] theorem joinHom_apply : S.joinHom U = S.join U := rfl
@[simp] theorem joinHom_scale : S.joinHom.scale = 1 := rfl

end Split

/-!
## Flags assembled from blocks
-/

variable [Measured C] [LengthComplete C]

namespace Sb

theorem ge_subScore (A : Sb X) (F : Score2 (Sb X)) (t : ℝ) :
    (A.subScore F).ge t = A.incl.pull (F.ge t) := by
  let r : RankLip (Sb X) (Sb A.obj) := {
    toFun := A.incl.pull
    monotone := A.incl.pull_mono
    map_bot := A.incl.pull_bot.trans A.incl_monic.ker
    map_top := A.incl.pull_top
    bound := ⟨1, zero_le_one, fun {x y} h => by
      simpa only [gap, inf_eq_right.mpr h, inf_eq_right.mpr (A.incl.pull_mono h), one_mul]
        using A.incl.gap_pull y x⟩ }
  exact Classical.epsilon_spec
    (p := fun G : Score2 (Sb A.obj) => ∀ t, G.ge t = A.incl.pull (F.ge t))
    ⟨r.mapScore2 F, fun _ => rfl⟩ t

theorem dist_subScore_le (A : Sb X) (F G : Score2 (Sb X)) :
    dist (A.subScore F) (A.subScore G) ≤ dist F G := by
  apply le_of_sq_le_sq _ dist_nonneg
  rw [← one_mul (dist F G ^ 2)]
  apply Score.d2_sq_le_of_gap zero_le_one F.l2 G.l2 (A.subScore F).l2 (A.subScore G).l2
  all_goals
    intro s t _
    rw [ge_subScore, ge_subScore, one_mul]
    exact Mor.gap_pull ..

end Sb

namespace Split

variable (S : Split X ι)

theorem ge_loc (i) (F : Score2 (Sb X)) (t : ℝ) :
    (S.loc i F).ge t = (S.block i).incl.pull (F.ge t) := Sb.ge_subScore ..

theorem rk_ge_loc (i) (F : Score2 (Sb X)) (t : ℝ) :
    rk ((S.loc i F).ge t) = rk (F.ge t ⊓ S.block i) := by
  rw [ge_loc, Sb.rk_pull_incl]

theorem rk_ge_loc_inf (i) (F G : Score2 (Sb X)) (s t : ℝ) :
    rk ((S.loc i F).ge s ⊓ (S.loc i G).ge t) = rk (F.ge s ⊓ G.ge t ⊓ S.block i) := by
  rw [ge_loc, ge_loc, ← Mor.pull_inf, Sb.rk_pull_incl]

theorem dist_loc_le (i) (F G : Score2 (Sb X)) : dist (S.loc i F) (S.loc i G) ≤ dist F G :=
  Sb.dist_subScore_le ..

theorem lipschitz_loc (i) : LipschitzWith 1 (S.loc i) := LipschitzWith.of_dist_le_mul
  (fun _ _ => by rw [NNReal.coe_one, one_mul]; exact dist_loc_le ..)

section

variable [Finite ι]
variable (f g : ∀ i, Score2 (Sb (S.block i).obj))

theorem StableScore.ext {S : Split X ι} {F G : Score2 (Sb X)}
    (hf : S.StableScore F) (hg : S.StableScore G)
    (h : ∀ i, S.loc i F = S.loc i G) : F = G := by
  refine Score2.ext (funext fun t => ?_)
  exact (hf t).eq_of_block (hg t) fun i => by
    rw [← Sb.pull_incl_eq_iff, ← ge_loc, ← ge_loc, h]

private theorem joinScore_eq :
    S.joinScore f = S.joinHom.mapScore2 (.pi f) := by
  let G := S.joinHom.mapScore2 (.pi f)
  have hg : S.StableScore G ∧ ∀ i, S.loc i G = f i := by
    refine ⟨fun t => S.stable_join _, fun i => ?_⟩
    refine Score2.ext (funext fun t => ?_)
    rw [ge_loc]
    exact S.pull_join (fun j => (f j).ge t) i
  have hg' : S.StableScore (S.joinScore f) ∧ ∀ i, S.loc i (S.joinScore f) = f i :=
    Classical.epsilon_spec (p := fun G => S.StableScore G ∧ ∀ i, S.loc i G = f i) ⟨G, hg⟩
  exact hg'.1.ext hg.1 (fun i => (hg'.2 i).trans (hg.2 i).symm)

theorem ge_joinScore (t : ℝ) :
    (S.joinScore f).ge t = S.join (fun i => (f i).ge t) := by rw [joinScore_eq]; rfl

theorem stable_joinScore : S.StableScore (S.joinScore f) := by
  intro t; rw [ge_joinScore]; exact S.stable_join _

@[simp] theorem loc_joinScore (i) : S.loc i (S.joinScore f) = f i := by
  refine Score2.ext (funext fun t => ?_); rw [ge_loc, ge_joinScore, pull_join]

theorem StableScore.join_loc {S : Split X ι} {F : Score2 (Sb X)} (hf : S.StableScore F) :
    S.joinScore (fun i => S.loc i F) = F :=
  (S.stable_joinScore _).ext hf (fun _ => loc_joinScore ..)

theorem ge_mixScore (F : ι → Score2 (Sb X)) (t : ℝ) :
    (S.mixScore F).ge t = S.mix (fun i => (F i).ge t) := by
  simp only [mixScore, ge_joinScore, ge_loc, join_pull]

theorem stable_mixScore (F : ι → Score2 (Sb X)) : S.StableScore (S.mixScore F) :=
  S.stable_joinScore _

@[simp] theorem loc_mixScore (F : ι → Score2 (Sb X)) (i) :
    S.loc i (S.mixScore F) = S.loc i (F i) := S.loc_joinScore _ _

theorem StableScore.mix_const {S : Split X ι} {F : Score2 (Sb X)} (hf : S.StableScore F) :
    S.mixScore (fun _ => F) = F := hf.join_loc

theorem joinScore_add :
    S.joinScore (fun i => f i + g i) = S.joinScore f + S.joinScore g := by
  have h : Score2.pi (fun i => f i + g i) = Score2.pi f + Score2.pi g :=
    Score2.coord_ext (by simp)
  rw [joinScore_eq, h, joinScore_eq, joinScore_eq]
  exact Score2.toScore_injective (RankHom.mapScore_add ..)

theorem joinScore_scale (a : ℝ) :
    S.joinScore (fun i => (f i).scale a) = (S.joinScore f).scale a := by
  have h : Score2.pi (fun i => (f i).scale a) = (Score2.pi f).scale a :=
    Score2.coord_ext (by simp)
  rw [joinScore_eq, h, joinScore_eq]
  exact Score2.toScore_injective (RankHom.mapScore_scale ..)

theorem joinScore_le (G : Score2 (Sb X)) :
    S.joinScore f ≤ G ↔ ∀ i, f i ≤ S.loc i G := by
  change (∀ t, _ ≤ _) ↔ ∀ i t, _ ≤ _
  simp only [ge_joinScore, ge_loc, S.gc_join .., Pi.le_def]
  exact forall_comm

theorem continuous_joinScore : Continuous S.joinScore := by
  have iso : Isometry S.joinHom.mapScore2 := Isometry.of_dist_eq fun _ _ => by
    rw [Score2.dist_eq, Score2.dist_eq]
    simp only [RankHom.toScore_mapScore2, RankHom.d2_mapScore, joinHom_scale, Real.sqrt_one,
      one_mul]
  rw [funext S.joinScore_eq]
  exact iso.continuous.comp Score2.continuous_pi

end

section

open MeasureTheory

variable [Fintype ι]
variable (f g : ∀ i, Score2 (Sb (S.block i).obj))

theorem law_joinScore : (S.joinScore f).law = ∑ i, (f i).law := by
  rw [joinScore_eq, RankHom.toScore_mapScore2, RankHom.law_mapScore,
    joinHom_scale, ENNReal.ofReal_one, one_smul]
  exact Score.law_eq_sum _

theorem pairLaw_joinScore :
    (S.joinScore f).pairLaw (S.joinScore g) = ∑ i, (f i).pairLaw (g i) := by
  refine Score.pairLaw_unique _ _ ⟨inferInstance, fun s t => ?_⟩
  rw [measureReal_def, Measure.finsetSum_apply,
    ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), ge_joinScore, ge_joinScore,
    ← join_inf, rk_join, rk_pi]
  exact Finset.sum_congr rfl fun i _ => (f i).pairLaw_real_Ici_prod_Ici _ s t

theorem pair_joinScore :
    (S.joinScore f).pair (S.joinScore g) = ∑ i, (f i).pair (g i) := by
  rw [joinScore_eq, joinScore_eq, RankHom.toScore_mapScore2, RankHom.toScore_mapScore2,
    RankHom.pair_mapScore, joinHom_scale, one_mul]
  exact Score.pair_eq_sum (Score2.pi f).l2 (Score2.pi g).l2

theorem dist_sq_joinScore :
    dist (S.joinScore f) (S.joinScore g) ^ 2 = ∑ i, dist (f i) (g i) ^ 2 := by
  rw [joinScore_eq, joinScore_eq, Score2.dist_eq, RankHom.toScore_mapScore2,
    RankHom.toScore_mapScore2, RankHom.d2_mapScore, joinHom_scale, Real.sqrt_one, one_mul]
  exact Score2.dist_pi_sq f g

variable (F G : ι → Score2 (Sb X))

theorem law_mixScore : (S.mixScore F).law = ∑ i, (S.loc i (F i)).law :=
  S.law_joinScore _

theorem pairLaw_mixScore :
    (S.mixScore F).pairLaw (S.mixScore G) = ∑ i, (S.loc i (F i)).pairLaw (S.loc i (G i)) :=
  S.pairLaw_joinScore ..

theorem pair_mixScore :
    (S.mixScore F).pair (S.mixScore G) = ∑ i, (S.loc i (F i)).pair (S.loc i (G i)) :=
  S.pair_joinScore ..

theorem dist_sq_mixScore :
    dist (S.mixScore F) (S.mixScore G) ^ 2 = ∑ i, dist (S.loc i (F i)) (S.loc i (G i)) ^ 2 :=
  S.dist_sq_joinScore ..

end

end Split

/-!
## Operations within the split locus
-/

namespace Split

variable (S : Split X ι)

theorem stable_constant (a : ℝ) : S.StableScore (.constant a) := by
  intro t
  rw [Score2.toScore_constant, Score.ge_constant]
  split <;> simp

theorem stable_zero : S.StableScore 0 := S.stable_constant _

theorem stable_ind (A : Sb X) : S.StableScore (.ind A) ↔ S.Stable A := by
  constructor
  · intro h
    simpa [(zero_lt_one (α := ℝ)).not_ge] using h 1
  · intro h t
    rw [Score2.toScore_ind, Score.ge_ind]
    split_ifs <;> simp [h]

@[simp] theorem loc_constant (i) (a : ℝ) :
    S.loc i (.constant a) = .constant a := by
  refine Score2.ext (funext fun t => ?_)
  simp only [ge_loc, Score2.toScore_constant, Score.ge_constant]
  split
  · exact Mor.pull_top ..
  · rw [Mor.pull_bot, (S.block i).incl_monic.ker]

@[simp] theorem loc_zero (i) : S.loc i 0 = 0 := S.loc_constant _ _

variable {S} {F G : Score2 (Sb X)}

theorem StableScore.map (hf : S.StableScore F) (f : ι → κ) : (S.map f).StableScore F :=
  fun t => (hf t).map f

theorem StableScore.inf (hf : S.StableScore F) (hg : S.StableScore G) :
    S.StableScore (F ⊓ G) := fun t => (hf t).inf (hg t)

theorem StableScore.sup (hf : S.StableScore F) (hg : S.StableScore G) :
    S.StableScore (F ⊔ G) := fun t => (hf t).sup (hg t)

variable [Finite ι]

theorem StableScore.add (hf : S.StableScore F) (hg : S.StableScore G) :
    S.StableScore (F + G) := by
  rw [← hf.join_loc, ← hg.join_loc, ← joinScore_add]
  exact S.stable_joinScore _

theorem StableScore.loc_add (hf : S.StableScore F) (hg : S.StableScore G) (i) :
    S.loc i (F + G) = S.loc i F + S.loc i G := by
  rw [← hf.join_loc, ← hg.join_loc, ← joinScore_add]
  simp only [loc_joinScore]

theorem StableScore.scale (hf : S.StableScore F) (a : ℝ) :
    S.StableScore (F.scale a) := by
  rw [← hf.join_loc, ← joinScore_scale]
  exact S.stable_joinScore _

theorem StableScore.loc_scale (hf : S.StableScore F) (a : ℝ) (i) :
    S.loc i (F.scale a) = (S.loc i F).scale a := by
  rw [← hf.join_loc, ← joinScore_scale]
  simp only [loc_joinScore]

variable (S)

theorem continuous_mixScore : Continuous S.mixScore :=
  S.continuous_joinScore.comp
    (continuous_pi fun i => (S.lipschitz_loc i).continuous.comp (continuous_apply i))

theorem stableScore_iff : S.StableScore F ↔ S.mixScore (fun _ => F) = F :=
  ⟨fun h => h.mix_const, fun h => h ▸ S.stable_mixScore _⟩

theorem isClosed_stableScore : IsClosed {F | S.StableScore F} := by
  simp only [stableScore_iff]
  exact isClosed_eq (S.continuous_mixScore.comp (continuous_pi fun _ => continuous_id))
    continuous_id

theorem mixScore_mono : Monotone S.mixScore := by
  intro F G h t
  rw [ge_mixScore, ge_mixScore]
  exact S.mix_mono (fun i => h i t)

@[simp] theorem mixScore_constant (a : ℝ) :
    S.mixScore (fun _ => .constant a) = .constant a :=
  (S.stable_constant _).mix_const

@[simp] theorem mixScore_zero : S.mixScore (fun _ => 0) = 0 := S.mixScore_constant _

variable {S} {f g : ι → Score2 (Sb X)}

theorem mixScore_inf (S : Split X ι) (f g : ι → Score2 (Sb X)) :
    S.mixScore (fun i => f i ⊓ g i) = S.mixScore f ⊓ S.mixScore g := by
  refine Score2.ext (funext fun t => ?_)
  simp only [Score2.toScore_inf, Score.ge_inf, ge_mixScore, mix_inf]

theorem mixScore_sup (hf : ∀ i, S.StableScore (f i)) (hg : ∀ i, S.StableScore (g i)) :
    S.mixScore (fun i => f i ⊔ g i) = S.mixScore f ⊔ S.mixScore g := by
  refine Score2.ext (funext fun t => ?_)
  simp only [Score2.toScore_sup, Score.ge_sup, ge_mixScore]
  exact S.mix_sup (fun i => hf i t) (fun i => hg i t)

theorem mixScore_add (hf : ∀ i, S.StableScore (f i)) (hg : ∀ i, S.StableScore (g i)) :
    S.mixScore (fun i => f i + g i) = S.mixScore f + S.mixScore g := by
  unfold mixScore
  rw [← joinScore_add]
  exact congrArg _ (funext fun i => (hf i).loc_add (hg i) i)

theorem mixScore_scale (hf : ∀ i, S.StableScore (f i)) (a : ℝ) :
    S.mixScore (fun i => (f i).scale a) = (S.mixScore f).scale a := by
  unfold mixScore
  rw [← joinScore_scale]
  exact congrArg _ (funext fun i => (hf i).loc_scale _ i)

theorem map_mixScore (S : Split X ι) [Finite κ] (p : ι → κ)
    {f : κ → Score2 (Sb X)} (hf : ∀ i, S.StableScore (f i)) :
    (S.map p).mixScore f = S.mixScore (f ∘ p) := by
  refine Score2.ext (funext fun t => ?_)
  rw [ge_mixScore, ge_mixScore]
  exact S.map_mix p (fun i => hf i t)

end OAI.NumberTheory.Langlands.Split
