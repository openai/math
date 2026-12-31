module

public import OAI.NumberTheory.Langlands.Score.ScoreDual
public import OAI.NumberTheory.Langlands.ScoreAction
import OAI.NumberTheory.Langlands.Score.ScoreDualAdd

/-!
# Duality on score space

Note the type `Lᵒᵈᵒᵈ` does not have definitionally the same `Ranked`
instance as `L`. We name `Score2.undual` the inverse of `Score2.dual`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Combinatorics.Langlands

open MeasureTheory

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
variable {G : Type*} [Group G] [MulAction G L] [RankAction G L] [ActsOnScores G]

namespace Score

theorem dual_l2 (x : Score L) : x.dual.L2 ↔ x.L2 := by
  rw [L2, law_dual, integrable_map_measure (by fun_prop) (by fun_prop), L2]
  simp [Function.comp_def]

theorem dual_smul (g : G) (x : Score L) : (g • x).dual = g • x.dual := by
  ext t
  rw [ge_dual, ge_smul, ge_dual, x.smul_eq, RankMono.gt_mapScore]
  rfl

end Score

namespace Score2

def dual (x : Score2 L) : Score2 Lᵒᵈ :=
  ⟨x.toScore.dual, (Score.dual_l2 _).mpr x.l2⟩

omit [Ranked L] [CutOK L] in
theorem dual_undual' (x : Score Lᵒᵈ) : (show Score L from x.dual).dual = x :=
  Score.dual_dual x

def undual (x : Score2 Lᵒᵈ) : Score2 L :=
  ⟨x.toScore.dual, (Score.dual_l2 _).mp (by rw [dual_undual']; exact x.l2)⟩

variable (x y : Score2 L)

@[simp] theorem toScore_dual : x.dual.toScore = x.toScore.dual := rfl

theorem mean_dual : x.dual.mean = -x.mean := Score.mean_dual _

theorem toScore_undual (z : Score2 Lᵒᵈ) : z.undual.toScore = z.toScore.dual := rfl

@[simp] theorem dual_undual (z : Score2 Lᵒᵈ) : z.undual.dual = z :=
  toScore_injective (dual_undual' z.toScore)

@[simp] theorem undual_dual : x.dual.undual = x :=
  toScore_injective (Score.dual_dual x.toScore)

@[simp] theorem dual_constant (a : ℝ) : (constant a : Score2 L).dual = constant (-a) :=
  toScore_injective (Score.dual_constant a)

@[simp] theorem dual_zero : (0 : Score2 L).dual = 0 := by
  change (constant 0 : Score2 L).dual = constant 0
  simpa only [neg_zero] using (dual_constant (L := L) 0)

@[simp] theorem dual_add : (x+y).dual = x.dual + y.dual :=
  toScore_injective (Score.dual_add _ _)

@[simp] theorem dual_le_dual : x.dual ≤ y.dual ↔ y ≤ x :=
  Score.dual_le_dual ..

@[simp] theorem dist_dual : dist x.dual y.dual = dist x y := Score.d2_dual ..

theorem isometry_dual : Isometry (dual (L := L)) :=
  Isometry.of_dist_eq dist_dual

theorem dual_smul (g : G) : (g • x).dual = g • x.dual :=
  toScore_injective (Score.dual_smul ..)

end Score2

namespace Centered

def dual (x : Centered L) : Centered Lᵒᵈ :=
  ⟨x.val.dual, by rw [Score2.mean_dual, x.mean_zero, neg_zero]⟩

def undual (x : Centered Lᵒᵈ) : Centered L :=
  ⟨x.val.undual, by rw [← neg_eq_zero, ← Score2.mean_dual, Score2.dual_undual, x.mean_zero]⟩

variable (x y : Centered L)

@[simp] theorem val_dual : x.dual.val = x.val.dual := rfl

@[simp] theorem val_undual (z : Centered Lᵒᵈ) : z.undual.val = z.val.undual := rfl

@[simp] theorem undual_dual : x.dual.undual = x := val_injective x.val.undual_dual

@[simp] theorem dual_undual (z : Centered Lᵒᵈ) : z.undual.dual = z :=
  val_injective z.val.dual_undual

@[simp] theorem dual_zero : (0 : Centered L).dual = 0 :=
  val_injective Score2.dual_zero

@[simp] theorem dual_add : (x+y).dual = x.dual + y.dual :=
  val_injective (Score2.dual_add ..)

@[simp] theorem dist_dual : dist x.dual y.dual = dist x y := Score2.dist_dual ..

theorem isometry_dual : Isometry (dual (L := L)) :=
  Isometry.of_dist_eq dist_dual

theorem dual_smul (g : G) : (g • x).dual = g • x.dual :=
  val_injective (x.val.dual_smul g)

end Centered
end OAI.NumberTheory.Langlands
