module

public import OAI.NumberTheory.Langlands.IndepPair.ScoreTensor
public import OAI.NumberTheory.Langlands.RankHomGrid
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Independent product grids

For a pair of tensor scores we can realize both on the independent product of their
factors' pair grids. Gives the product law and simultaneous interpolation in P1
calculus:products (via grid criterion, no need to reduce to finite flags).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Combinatorics.Langlands

open MeasureTheory Set

variable {L M N Ω Θ : Type*}
  [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  [CompleteLattice N] [Ranked N] [CutOK N]
  [PartialOrder Ω] [MeasurableSpace Ω] [StandardBorelSpace Ω] [UpperCodes Ω]
  [PartialOrder Θ] [MeasurableSpace Θ] [StandardBorelSpace Θ] [UpperCodes Θ]
  (P : IndepPair L M N)

namespace IndepPair

variable (A : Grid Ω L) (B : Grid Θ M)

theorem exists_joint :
    ∃ K, Grid.Joint (P.leftHom.mapGrid A) (P.rightHom.mapGrid B) K := by
  apply Grid.exists_joint
  constructor
  · intro u _ s t hs ht
    change P.rect (A.cut (s ∪ t)) (B.cut u) = _
    rw [A.cut_union hs ht, sup_rect]
    rfl
  · intro u _ s t hs ht
    change P.swap.rect (B.cut (s ∪ t)) (A.cut u) = _
    rw [B.cut_union hs ht, sup_rect]
    rfl

/-- Independent product. -/
def tensorGrid : Grid (Ω × Θ) N :=
  (P.exists_joint A B).choose

theorem joint_tensorGrid :
    Grid.Joint (P.leftHom.mapGrid A) (P.rightHom.mapGrid B) (P.tensorGrid A B) :=
  (P.exists_joint A B).choose_spec

theorem cut_tensorGrid_prod {s t} (hs : UpperEvent s) (ht : UpperEvent t) :
    (P.tensorGrid A B).cut (s ×ˢ t) = P.rect (A.cut s) (B.cut t) :=
  (P.joint_tensorGrid A B).cut_prod hs ht

@[simp] theorem law_tensorGrid :
    (P.tensorGrid A B).law = A.law.prod B.law := by
  refine UpperCodes.measure_ext_prod fun s t hs ht => ?_
  rw [← Grid.rk_cut _ (hs.prod ht), cut_tensorGrid_prod _ _ _ hs ht, rk_rect,
    A.rk_cut hs, B.rk_cut ht]
  simp [measureReal_def]

end IndepPair

namespace Grid.Realizes

variable {A : Grid Ω L} {B : Grid Θ M}
  {F : Score L} {G : Score M} {f : Ω → ℝ} {g : Θ → ℝ}

theorem tensor (hf : A.Realizes F f) (hg : B.Realizes G g) :
    (P.tensorGrid A B).Realizes (P.tensor F G) (fun p => f p.1 + g p.2) :=
  have h := P.joint_tensorGrid A B
  ((hf.mapGrid P.leftHom).fst h).add ((hg.mapGrid P.rightHom).snd h)

end Grid.Realizes

namespace IndepPair

variable (F : Score L) (G : Score M) (F' : Score L) (G' : Score M)

theorem law_tensor :
    (P.tensor F G).law = (F.law.prod G.law).map (fun p => p.1 + p.2) := by
  rw [(F.realizes.tensor P G.realizes).law, law_tensorGrid, Score.law_grid, Score.law_grid]

theorem pairLaw_tensor :
    (P.tensor F G).pairLaw (P.tensor F' G') =
      ((F.pairLaw F').prod (G.pairLaw G')).map (fun p => p.1 + p.2) := by
  rw [((F.realizes_fst F').tensor P (G.realizes_fst G')).pairLaw
    ((F.realizes_snd F').tensor P (G.realizes_snd G')), law_tensorGrid,
    Score.law_pairGrid, Score.law_pairGrid]
  rfl

theorem tensor_sup_left :
    P.tensor (F ⊔ F') G = P.tensor F G ⊔ P.tensor F' G := by
  have hf := F.realizes_fst F'
  have hf' := F.realizes_snd F'
  rw [((hf.sup hf').tensor P G.realizes).eq_iff
    ((hf.tensor P G.realizes).sup (hf'.tensor P G.realizes))]
  exact .of_forall fun _ => (max_add_add_right ..).symm

theorem tensor_inf_left :
    P.tensor (F ⊓ F') G = P.tensor F G ⊓ P.tensor F' G := by
  have hf := F.realizes_fst F'
  have hf' := F.realizes_snd F'
  rw [((hf.inf hf').tensor P G.realizes).eq_iff
    ((hf.tensor P G.realizes).inf (hf'.tensor P G.realizes))]
  exact .of_forall fun _ => (min_add_add_right ..).symm

theorem tensor_sup_right :
    P.tensor F (G ⊔ G') = P.tensor F G ⊔ P.tensor F G' := by
  simpa only [swap_tensor] using P.swap.tensor_sup_left G F G'

theorem tensor_inf_right :
    P.tensor F (G ⊓ G') = P.tensor F G ⊓ P.tensor F G' := by
  simpa only [swap_tensor] using P.swap.tensor_inf_left G F G'

theorem tensor_add :
    P.tensor (F + F') (G + G') = P.tensor F G + P.tensor F' G' := by
  have hf := F.realizes_fst F'
  have hf' := F.realizes_snd F'
  have hg := G.realizes_fst G'
  have hg' := G.realizes_snd G'
  rw [((hf.add hf').tensor P (hg.add hg')).eq_iff ((hf.tensor P hg).add (hf'.tensor P hg'))]
  exact .of_forall fun _ => add_add_add_comm ..

theorem tensor_scale (t : ℝ) :
    P.tensor (F.scale t) (G.scale t) = (P.tensor F G).scale t := by
  rw [((F.realizes.scale_max t).tensor P (G.realizes.scale_max t)).eq_iff
    ((F.realizes.tensor P G.realizes).scale_max t)]
  exact .of_forall fun _ => (mul_add ..).symm

theorem tensor_addConst_left (c : ℝ) :
    P.tensor (F.addConst c) G = (P.tensor F G).addConst c := by
  rw [((F.realizes.addConst c).tensor P G.realizes).eq_iff
    ((F.realizes.tensor P G.realizes).addConst c)]
  exact .of_forall fun _ => add_right_comm ..

theorem tensor_addConst_right (c : ℝ) :
    P.tensor F (G.addConst c) = (P.tensor F G).addConst c := by
  simpa only [swap_tensor] using P.swap.tensor_addConst_left G F c

theorem tensor_constant_right (c : ℝ) :
    P.tensor F (.constant c) = (P.leftHom.mapScore F).addConst c := by
  rw [tensor, RankHom.mapScore_constant]
  have h := (P.leftHom.mapScore F).realizes
  rw [(h.add (Grid.realizes_constant _ c)).eq_iff (h.addConst c)]

theorem tensor_constant_left (c : ℝ) :
    P.tensor (.constant c) G = (P.rightHom.mapScore G).addConst c := by
  rw [tensor, RankHom.mapScore_constant]
  have h := (P.rightHom.mapScore G).realizes
  rw [((Grid.realizes_constant _ c).add h).eq_iff (h.addConst c)]
  exact .of_forall fun _ => add_comm ..

@[simp] theorem tensor_constant (a b : ℝ) :
    P.tensor (.constant a) (.constant b) = .constant (a + b) := by
  rw [tensor, RankHom.mapScore_constant, RankHom.mapScore_constant]
  let K := (0 : Score N).grid
  rw [((K.realizes_constant a).add (K.realizes_constant b)).eq_iff (K.realizes_constant _)]

@[simp] theorem tensor_zero : P.tensor F 0 = P.leftHom.mapScore F := by
  rw [tensor, RankHom.mapScore_zero]
  have h := (P.leftHom.mapScore F).realizes
  rw [(h.add (Grid.realizes_zero _)).eq_iff h]
  exact .of_forall fun _ => add_zero _

@[simp] theorem zero_tensor : P.tensor 0 G = P.rightHom.mapScore G := by
  rw [tensor, RankHom.mapScore_zero]
  have h := (P.rightHom.mapScore G).realizes
  rw [((Grid.realizes_zero _).add h).eq_iff h]
  exact .of_forall fun _ => zero_add _

theorem tensor_le_tensor_left_iff (hp : 0 < rk (⊤ : M)) :
    P.tensor F G ≤ P.tensor F' G ↔ F ≤ F' := by
  have hf := F.realizes_fst F'
  have hf' := F.realizes_snd F'
  have hj := P.joint_tensorGrid (F.pairGrid F') G.grid
  rw [(hf.tensor P G.realizes).le_iff (hf'.tensor P G.realizes),
    ← P.leftHom.mapScore_le_mapScore_iff _ _ hp,
    ((hf.mapGrid _).fst hj).le_iff ((hf'.mapGrid _).fst hj)]
  simp [Filter.EventuallyLE]

theorem tensor_le_tensor_right_iff (hp : 0 < rk (⊤ : L)) :
    P.tensor F G ≤ P.tensor F G' ↔ G ≤ G' := by
  simpa only [swap_tensor] using P.swap.tensor_le_tensor_left_iff G F G' hp

end IndepPair

namespace Score

variable {F : Score L} {G : Score M}

theorem InRange.tensor {a b c d} (hf : F.InRange a b) (hg : G.InRange c d) :
    (P.tensor F G).InRange (a + c) (b + d) := by
  rw [InRange, ← P.tensor_constant, ← P.tensor_constant]
  exact ⟨P.tensor_mono hf.1 hg.1, P.tensor_mono hf.2 hg.2⟩

theorem Bounded.tensor (hf : F.Bounded) (hg : G.Bounded) : (P.tensor F G).Bounded := by
  obtain ⟨_, _, hf⟩ := hf
  obtain ⟨_, _, hg⟩ := hg
  exact ⟨_, _, hf.tensor P hg⟩

end OAI.NumberTheory.Langlands.Score
