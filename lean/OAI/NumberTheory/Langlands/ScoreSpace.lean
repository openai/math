module

public import OAI.NumberTheory.Langlands.Score.Bounds
import OAI.NumberTheory.Langlands.Score.Concavity

/-!
# Score space

`Score2 L` is the space of scored flags with finite second moment. Metric and algebra API.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

namespace Score.L2

variable {F G : Score L}

theorem add (hf : F.L2) (hg : G.L2) : (F + G).L2 := hf.add' hg
theorem sup (hf : F.L2) (hg : G.L2) : (F ⊔ G).L2 := hf.sup' hg
theorem inf (hf : F.L2) (hg : G.L2) : (F ⊓ G).L2 := hf.inf' hg
theorem scale (hf : F.L2) (t : ℝ) : (F.scale t).L2 := hf.scale' t
theorem addConst (hf : F.L2) (t : ℝ) : (F.addConst t).L2 := hf.addConst' t

end Score.L2

namespace Score2

def constant (a : ℝ) : Score2 L := ⟨_, (Score.bounded_constant a).l2⟩
def ind (x : L) : Score2 L := ⟨_, (Score.bounded_ind x).l2⟩

def scale (F : Score2 L) (a : ℝ) : Score2 L := ⟨_, F.l2.scale a⟩
def addConst (F : Score2 L) (a : ℝ) : Score2 L := ⟨_, F.l2.addConst a⟩

instance : Zero (Score2 L) where
  zero := constant 0

instance : Add (Score2 L) where
  add F G := ⟨_, F.l2.add G.l2⟩

instance : Lattice (Score2 L) where
  sup F G := ⟨_, F.l2.sup G.l2⟩
  inf F G := ⟨_, F.l2.inf G.l2⟩
  le_sup_left _ _ := le_sup_left (α := Score L)
  le_sup_right _ _ := le_sup_right (α := Score L)
  sup_le _ _ _ := sup_le (α := Score L)
  inf_le_left _ _ := inf_le_left (α := Score L)
  inf_le_right _ _ := inf_le_right (α := Score L)
  le_inf _ _ _ := le_inf (α := Score L)

instance : MetricSpace (Score2 L) where
  dist F G := F.d2 G
  dist_self F := by exact F.toScore.d2_self
  dist_comm F G := by exact F.toScore.d2_comm G
  dist_triangle F G H := by exact Score.d2_triangle F.l2 G.l2 H.l2
  eq_of_dist_eq_zero {F G} h := by exact toScore_injective (Score.eq_of_d2_eq_zero F.l2 G.l2 h)

variable (F G : Score2 L)

theorem dist_eq : dist F G = F.d2 G := rfl

@[simp] theorem toScore_constant (a : ℝ) :
    (constant a : Score2 L).toScore = Score.constant a := rfl

@[simp] theorem toScore_ind (x : L) : (ind x).toScore = Score.ind x := rfl
@[simp] theorem toScore_zero : (0 : Score2 L).toScore = 0 := rfl
@[simp] theorem toScore_add : (F + G).toScore = F.toScore + G.toScore := rfl
@[simp] theorem toScore_sup : (F ⊔ G).toScore = F.toScore ⊔ G.toScore := rfl
@[simp] theorem toScore_inf : (F ⊓ G).toScore = F.toScore ⊓ G.toScore := rfl

@[simp] theorem toScore_scale (a : ℝ) :
    (F.scale a).toScore = F.toScore.scale a := rfl

@[simp] theorem toScore_addConst (a : ℝ) :
    (F.addConst a).toScore = F.toScore.addConst a := rfl

end OAI.NumberTheory.Langlands.Score2
