module

public import OAI.NumberTheory.Langlands.RankedCentered
public import OAI.Combinatorics.Langlands.RankAction
public import OAI.NumberTheory.Langlands.RankMono.RankMonoScoreLaw
import OAI.NumberTheory.Langlands.RankMono.RankMonoScoreSpace

/-!
# Rank action on scores

Only install actions for groups opting in via the `ActsOnScores` tag.
When adding an instance, ensure no other action instance (e.g. tautological
action of a permutation group or scalar multiplication) would overlap.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Combinatorics.Langlands

/-- Opt-in tag: actions on scores should be induced by actions on cuts. -/
class ActsOnScores (G : Type*) : Prop where

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
variable {G : Type*} [Group G] [MulAction G L] [RankAction G L]
variable (g : G)

instance [ActsOnScores G] : SMul G (Score L) where
  smul g := (RankAction.map L g).mapScore

namespace Score
variable [ActsOnScores G]

variable (x : Score L)

@[simp] theorem ge_smul (t) : (g • x).ge t = g • x.ge t := rfl

instance : MulAction G (Score L) where
  one_smul x := by ext; simp
  mul_smul g h x := by ext; simp [mul_smul]

theorem smul_eq : g • x = (RankAction.map L g).mapScore x := rfl

@[simp] theorem mean_smul : (g • x).mean = x.mean := by
  simp [smul_eq, RankMono.mean_mapScore]

end Score

instance [ActsOnScores G] : SMul G (Score2 L) where
  smul g := (RankAction.map L g).mapScore2

namespace Score2
variable [ActsOnScores G]

variable (x y : Score2 L)

@[simp] theorem toScore_smul : (g • x).toScore = g • x.toScore := rfl

instance : MulAction G (Score2 L) where
  one_smul _ := toScore_injective (one_smul G _)
  mul_smul g h _ := toScore_injective (mul_smul g h _)

theorem smul_eq : g • x = (RankAction.map L g).mapScore2 x := rfl

private theorem nonexp : dist (g • x) (g • y) ≤ dist x y := by
  simpa [smul_eq] using (RankAction.map L g).dist_le x y

@[simp] theorem dist_smul : dist (g • x) (g • y) = dist x y :=
  le_antisymm (nonexp ..) (by simpa using nonexp g⁻¹ (g • x) (g • y))

@[simp] theorem smul_zero : g • (0 : Score2 L) = 0 :=
  (RankAction.map L g).mapScore2_zero

@[simp] theorem smul_ind (z : L) : g • ind z = ind (g • z) :=
  (RankAction.map L g).mapScore2_ind z

theorem smul_add : g • (x + y) = g • x + g • y :=
  (RankAction.map L g).mapScore2_add _ _ fun _ _ => RankAction.inf ..

theorem isometry_smul : Isometry (g • · : Score2 L → Score2 L) :=
  Isometry.of_dist_eq (dist_smul g)

end Score2

variable [ActsOnScores G]

namespace Centered

instance : MulAction G (Centered L) where
  smul g x := ⟨g • x.val, by simp⟩
  one_smul _ := val_injective (one_smul G _)
  mul_smul g h _ := val_injective (mul_smul g h _)

variable (x y : Centered L)

@[simp] theorem val_smul : (g • x).val = g • x.val := rfl

@[simp] theorem dist_smul : dist (g • x) (g • y) = dist x y :=
  Score2.dist_smul g x.val y.val

@[simp] theorem smul_zero : g • (0 : Centered L) = 0 :=
  val_injective (Score2.smul_zero _)

theorem smul_add : g • (x + y) = g • x + g • y :=
  val_injective (Score2.smul_add ..)

theorem isometry_smul : Isometry (g • · : Centered L → Centered L) :=
  Isometry.of_dist_eq (dist_smul g)

end Centered

end OAI.NumberTheory.Langlands
