module

public import OAI.NumberTheory.Langlands.Win.RawFlow
public import OAI.NumberTheory.Langlands.Win.Copy.RawCopy
import Mathlib.Tactic.FieldSimp

/-!
# Transporting copies of cuts by window flows

Restriction and projection of the flow transport the corresponding
copies. Use equality of expected ranks to upgrade the automatic
inclusion (either direction).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Win.RawFlow

variable {C : Ac.{0}} [Abel C] [Measured C] {X Y : Win C}
variable {S : GradeSys} {c : Clock X} {d : Clock Y} {r s : ℝ}
variable {B : Shares} {w v : PosReal} (F : RawFlow X w v B)
variable (P : Copy S c) (x : B → S.win w) (y : S.win v)

private theorem mean_length (h : Law X r) :
    rk (F.map (fun i => P.map w (x i))) =
      len C (X 0 v) * B.avg (fun i => rk (x i)) := by
  rw [F.length, Shares.avg, Shares.avg, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [P.length, h.len w.property.le, h.len v.property.le, sub_zero, sub_zero]
  field_simp [w.property.ne']

theorem match_rank (hx : Law X r) (hy : Law Y s)
    (h : F.map (fun i => P.map w (x i)) = P.map v y)
    (G : RawFlow Y w v B) (Q : Copy S d)
    (hle : len C (Y 0 v) ≤ len C (X 0 v)) :
    rk (G.map (fun i => Q.map w (x i))) = rk (Q.map v y) := by
  rw [G.mean_length Q x hy, Q.length]
  rcases (Length.nonneg (len C) (Y 0 v)).eq_or_lt with hz | hp
  · rw [← hz, zero_mul, zero_mul]
  congr 1
  apply mul_left_cancel₀ (hp.trans_le hle).ne'
  rw [← F.mean_length P x hx, h, P.length]

theorem match_pull (hx : Law X r) (hy : Law Y s)
    (h : F.map (fun i => P.map w (x i)) = P.map v y)
    (f : Mor Y X) (hf : ∀ a b, (f.seg a b).Monic)
    (Q : Copy S d)
    (hQ : ∀ w z, Q.map w z = (f.seg 0 w).pull (P.map w z)) :
    (F.pull hx.toExact hy f hf).map (fun i => Q.map w (x i)) = Q.map v y := by
  refine eq_of_le_of_rk_ge ?_ (F.match_rank P x y hx hy h _ Q
    (Length.monic_le _ (hf _ _))).ge
  simp only [hQ]
  rw [← h]
  exact F.pull_le ..

theorem match_push (hx : Law X r) (hy : Law Y s)
    (h : F.map (fun i => P.map w (x i)) = P.map v y)
    (f : Mor X Y) (hf : ∀ a b, (f.seg a b).Epic)
    (Q : Copy S d)
    (hQ : ∀ w z, Q.map w z = (f.seg 0 w).push (P.map w z)) :
    (F.push hx hy f hf).map (fun i => Q.map w (x i)) = Q.map v y := by
  symm
  refine eq_of_le_of_rk_ge ?_ (F.match_rank P x y hx hy h _ Q
    (Length.epic_le _ (hf _ _))).le
  simp only [hQ]
  rw [← h]
  exact F.le_push ..

end OAI.NumberTheory.Langlands.Win.RawFlow
