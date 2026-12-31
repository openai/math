module

public import OAI.NumberTheory.Langlands.TensorFunctorComposition
public import OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan.Span
public import OAI.NumberTheory.Langlands.TFun
public import OAI.NumberTheory.Langlands.WireSys.Attained
public import OAI.NumberTheory.Langlands.GenericCylinder
public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Canopy
import OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan.Actions
import OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan.Framed

/-!
# From span to canopy

The spectator descent property follows from attainment.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan

open CategoryTheory.Langlands
open scoped Ac

variable [GenericKit.{0}]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable [LocalCore C] [SemTensor C] [TailTensor C]

variable {N : Ac.{0}} [Tensor N]
variable {J : TFun N (FB C)}

open Stack
variable {X : FB C}
variable [Subsingleton (Eval C)]

lemma drops (attained : (J.seq (genT C)).wireSys.Attained)
    {Y : FB C} (vx : Wired J X) (vy : Wired J Y) (hy : area Y = 1) : Drops X Y := by
  obtain ⟨A, ⟨i⟩⟩ := vx
  obtain ⟨B, ⟨j⟩⟩ := vy
  intro y
  let a : (J.seq (genT C)).Frame A (gen C X) := ⟨(gen C).iso i.symm⟩
  let b : (J.seq (genT C)).Frame B (gen C Y) := ⟨(gen C).iso j.symm⟩
  exact framed a b hy y

namespace Span

def canopy (L : Span X) : Canopy X X :=
  ⟨L.A, L.B, L.K, L.j, L.k⟩

variable {L : Span X} {r : ℝ}

lemma Rates.setup (h : L.Rates J r) (attained : (J.seq (genT C)).wireSys.Attained)
    (vx : Wired J X) : L.canopy.SetUp r :=
  ⟨L.jm, L.km, h.left, h.right, drops attained vx h.wire h.right⟩

private lemma error {Y Z : FB C} {i : Mor Z (X ⊗ₒ Y)} (hi : i.StrictMono)
    {S : Cut X} {U : Cut Z} (le : ship i U ≤ rect S ⊤)
    {ε m : ℝ} (he : 0 ≤ ε) (bd : rk S * area Y ≤ m)
    (paid : (1-ε) * (rk S * area Y) ≤ rk U) :
    rdist (ship i U) (rect S ⊤) ≤ ε * m := by
  rw [rdist_of_le le, rank_ship hi, rank_rect, rank_top]
  exact le_trans (by linarith only [paid])
    (mul_le_mul_of_nonneg_left bd he)

lemma Rates.shelter (h : L.Rates J r) {S T : Cut X} {ε m : ℝ} (he : 0 ≤ ε)
    (left : rk S ≤ m) (right : rk T ≤ m * r)
    (fit : L.Fits (1-ε) S T) :
    L.canopy.Shelter S T (ε * (m * r)) := by
  obtain ⟨U, i, j, p, q⟩ := fit
  refine ⟨U, error L.jm i he ?_ p, error L.km j he ?_ q⟩
  · rw [← h.left]
    exact mul_le_mul_of_nonneg_right left (area_nonneg _)
  · rwa [h.right, mul_one]

end Span
end OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan
