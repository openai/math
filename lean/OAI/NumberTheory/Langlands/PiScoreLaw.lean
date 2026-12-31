module

public import OAI.NumberTheory.Langlands.Score.PiScore
public import OAI.NumberTheory.Langlands.ScoreLaw
import OAI.NumberTheory.Langlands.Score.RankedLaw

/-!
# Moments of product scores

Defines also `Score2.pi` and `Score2.coord`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace OAI.NumberTheory.Langlands

variable {ι : Type*} {L : ι → Type*} [∀ i, CompleteLattice (L i)]
  [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]

namespace Score

open Combinatorics.Langlands

theorem law_eq_sum [Fintype ι] (F : Score (∀ i, L i)) :
    F.law = ∑ i, (F.coord i).law := by
  refine F.law_unique ⟨inferInstance, fun t => ?_⟩
  rw [measureReal_def, Measure.finsetSum_apply,
    ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), rk_pi]
  exact Finset.sum_congr rfl (fun i _ => (F.coord i).law_real_Ici t)

section

variable [Finite ι] (F : Score (∀ i, L i)) (f : ∀ i, Score (L i))

theorem l1_iff_coord : F.L1 ↔ ∀ i, (F.coord i).L1 := by
  cases nonempty_fintype ι
  simp [L1, F.law_eq_sum, integrable_finsetSum_measure]

theorem l2_iff_coord : F.L2 ↔ ∀ i, (F.coord i).L2 := by
  cases nonempty_fintype ι
  simp [L2, F.law_eq_sum, integrable_finsetSum_measure]

@[simp] theorem l1_pi : (pi f).L1 ↔ ∀ i, (f i).L1 := (pi f).l1_iff_coord
@[simp] theorem l2_pi : (pi f).L2 ↔ ∀ i, (f i).L2 := (pi f).l2_iff_coord

end

theorem mean_eq_sum [Fintype ι] {F : Score (∀ i, L i)} (h : F.L1) :
    F.mean = ∑ i, (F.coord i).mean := by
  unfold mean
  rw [F.law_eq_sum]
  exact integral_finsetSum_measure fun i _ => F.l1_iff_coord.mp h i

end Score

namespace Score2

variable [Finite ι]

/-- One score in each coordinate. -/
def pi (f : ∀ i, Score2 (L i)) : Score2 (∀ i, L i) where
  toScore := .pi (fun i => (f i).toScore)
  l2 := (Score.l2_pi _).mpr fun i => (f i).l2

/-- Extract a component. -/
def coord (i : ι) (F : Score2 (∀ i, L i)) : Score2 (L i) where
  toScore := F.toScore.coord i
  l2 := F.l2_iff_coord.mp F.l2 i

variable (F G : Score2 (∀ i, L i)) (i : ι) (f : ∀ i, Score2 (L i))

@[simp] theorem coord_pi : (pi f).coord i = f i := rfl
@[simp] theorem pi_coord : pi (fun i => F.coord i) = F := rfl

@[simp] theorem toScore_pi : (pi f).toScore = Score.pi (fun i => (f i).toScore) := rfl

@[simp] theorem toScore_coord : (F.coord i).toScore = F.toScore.coord i := rfl

theorem le_iff_coord : F ≤ G ↔ ∀ i, F.coord i ≤ G.coord i := Score.le_iff_coord ..

theorem coord_ext {F G : Score2 (∀ i, L i)} (h : ∀ i, F.coord i = G.coord i) : F = G :=
  congrArg pi (funext h)

end Score2

end OAI.NumberTheory.Langlands
