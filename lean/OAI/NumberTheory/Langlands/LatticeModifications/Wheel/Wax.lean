module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wheel.Clay
public import OAI.NumberTheory.Langlands.Transverse.Balance
public import OAI.NumberTheory.Langlands.OfCategoryRank
import OAI.NumberTheory.Langlands.Length.WinLength
import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Fill
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.PayTensor

/-!
# Rich lists fill under perfect projections

Even *finite-width* images fill. Use visible thickness to charge
rectangles against arbitrary cylinders, giving the balance needed
to invoke perfection at the window PP.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wheel

open CategoryTheory.Langlands

open scoped Ac
open Depths Transverse PointJob

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
  [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
  {X Y B R : FB C} {d m c δ : ℝ}

local notation "L" d:max => AF.ppLength (win (C := C) d) (len C)

lemma win_eval (d : ℝ) :
    Transverse.Eval width (winTensorPP C d) (L d) where
  mono := AF.ppLength_mono ..
  cyl B X S := ((strip d X B).rk_apply S).trans (mul_comm ..)

omit [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)] in
lemma top_rank (hd : 0 < d) (X : FB C) :
    rk (⊤ : Sb (win d X)) = d * width X := by
  rw [Sb.rk_top,Length.win_eq,max_eq_left hd.le,width]

lemma balanced (hd : 0 < d) (le : m ≤ c) (S : Sb (win d X))
    (vis : m ≤ width X - (len C).profile S.quot 0) :
    Balanced width (winTensorPP C d) (L d) (X := X) S c (rk S - d*m) := by
  intro Y U
  rw [(win_eval d).rect_comm,TensorPP.rect, winTensorPP_cyl, winTensorPP_lcyl]
  change Sb (win d Y) at U
  change rk (strip d X Y S ⊓ (⊤ : Sb (win d X)).tensor U) ≤ rk U * _ + _
  have g : m * gap ⊤ U ≤ gap (strip d X Y S) ((⊤ : Sb (win d X)).tensor U) :=
    Rates.mul_gap_le_gap_tensor vis _ _ (killed_win ..)
  rw [gap,gap,top_inf_eq,top_rank hd] at g
  have h : rk (strip d X Y S) = width Y * rk S := (strip d X Y).rk_apply S
  rw [h] at g
  linarith only [g, mul_le_mul_of_nonneg_left le (show 0 ≤ rk U from (len C).sb_nonneg U)]

variable {f : Mor (X ⊗ₒ B) R} (proj : Projects width f c 0)
include proj

lemma lower (hd : 0 < d) (le : m ≤ c) (S : Sb (win d X))
    (vis : m ≤ width X - (len C).profile S.quot 0) :
    d * m * width B ≤ rk (turn f d S) := by
  have h := proj.image (win_eval d) (balanced hd le S vis)
  rw [mul_zero,sub_zero] at h
  exact (congrArg (· * width B) (sub_sub_cancel (rk S) _).symm).trans_le h

variable [GenericKit.{0}] [LengthComplete C]

lemma rich_fill (p : Pays B c) (wr : width R = 1)
    (pos : 0 < δ) (s : Finset (Sb (gen C X)))
    (rich : ∀ H : ℝ, 0 < H → (1-δ)*c*H ≤ rk (bid H s)) (hd : 0 < d) :
    gap ⊤ (turn f d (bid d s)) ≤ δ * d := by
  have le : (1-δ) * c ≤ c := mul_le_of_le_one_left p.pos.le (by linarith)
  rw [gap,top_rank hd,wr,top_inf_eq,sub_le_comm]
  apply le_trans _ (lower proj hd le _ (Seed.visible_of_down hd ?_))
  · rw [mul_assoc d,mul_assoc,p.fee]
    exact le_of_eq (by ring)
  · intro H hH h
    simp only [bid, Rates.push_fin_sup, genRed_down]
    exact rich H hH

end OAI.NumberTheory.Langlands.LatticeModifications.Wheel
