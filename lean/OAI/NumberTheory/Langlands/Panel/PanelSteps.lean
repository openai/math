module

public import OAI.NumberTheory.Langlands.Panel.PanelBasic
public import OAI.NumberTheory.Langlands.Split.Steps.SplitSteps

/-! Finite scalar layers as splittings. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Panel

open scoped Ac

variable {Ω ι : Type} [Fintype ι] {C D : Ac}
variable [Abel C] [Measured C] [Abel D] [Measured D]
variable (P : Panel Ω C D) (p : Page Ω ι) (x : ι → ℝ)
variable {n : ℕ} (c : Fin (n+1) → ℝ) (hc : Antitone c)
variable (X : C)

private def cut : ℕ → Mor (P.J X) (P.J X)
  | 0 => 0
  | j+1 => if h : j < n then
      (P.proj p x (c (Fin.castSucc ⟨j,h⟩))).app X else aid _

include hc in
private theorem cut_seq (i j) :
    cut P p x c X i ≫ₐ cut P p x c X j = cut P p x c X (min i j) := by
  cases i with
  | zero => simp [cut]
  | succ i =>
    cases j with
    | zero => simp [cut]
    | succ j =>
      rcases le_total i j with h|h
      · rw [min_eq_left (by omega), cut, cut]
        split_ifs
        · exact P.laws.lower _ _ rfl (hc h) X
        · simp
        · omega
        · simp
      · rw [min_eq_right (by omega), cut, cut]
        split_ifs
        · rw [P.laws.comm]
          exact P.laws.lower _ _ rfl (hc h) X
        · omega
        · simp
        · simp

private def steps : Split.Steps (P.J X) (n+1) where
  cut := cut P p x c X
  first := rfl
  last := by simp [cut]
  seq := cut_seq P p x c hc X

/-- The finite band splitting. -/
def bandsSplit : Split (P.J X) (Fin (n+1)) := (steps P p x c hc X).split

theorem bandsSplit_threshold (j : Fin n) :
    (P.bandsSplit p x c hc X).part (Set.Iic j.castSucc) =
      P.slice X (p.point x) (c j.castSucc) := by
  rw [Split.part, bandsSplit, Split.Steps.split_proj_Iic, slice_point]
  simp [steps, cut]

theorem bandsSplit_natural {X Y} (f : Mor X Y) (a) :
    P.J.map f ≫ₐ (P.bandsSplit p x c hc Y).proj a =
    (P.bandsSplit p x c hc X).proj a ≫ₐ P.J.map f := by
  apply Split.Steps.natural
  intro i
  cases i with
  | zero => simp [steps, cut]
  | succ i =>
    simp only [steps, cut]
    split
    · exact AT.natural ..
    · simp

theorem bandsSplit_stable (y) (t) :
    (P.bandsSplit p x c hc X).Stable (P.slice X (p.point y) t) := by
  rw [slice_point]
  intro a
  have h := Split.Steps.natural (steps P p x c hc X) (steps P p x c hc X)
    ((P.proj p y t).app X) (fun i => by
      cases i with
      | zero => simp [steps, cut]
      | succ i =>
        simp only [steps, cut]
        split
        · exact P.laws.comm ..
        · simp) a
  rintro _ ⟨z,rfl⟩
  rw [bandsSplit, ← Mor.seq_apply, h, Mor.seq_apply]
  exact ⟨_,rfl⟩

end OAI.NumberTheory.Langlands.Panel
