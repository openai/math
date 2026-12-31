module

public import OAI.NumberTheory.Langlands.Low.VatCore
import OAI.NumberTheory.Langlands.GraphSquare
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Closing arrows in a through amplifier
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Low

open CategoryTheory.Langlands

open scoped Ac

variable {N C : Ac.{0}} [Tensor N]
  [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)]
variable {S : Store.{0}} {B : ChartBook S}
variable {F : TFun N (FB C)} {K : PackOn B N}
variable {X Y : N} {d c : ℝ}

namespace Pot

omit [Subsingleton (Eval C)]

theorem zero (M : Pot F) (h : d ≤ 0) (X) : IsZeroA (M.W.eval d X) :=
  len_faithful _ _ (by rw [M.W.len_eval, max_eq_right h, zero_mul])

theorem cut_eq (M : Pot F) (h : d ≤ 0) (p q : Sb (M.W.eval d X)) : p = q := by
  ext x
  rw [(M.zero h _).all_eq_zero x]
  exact iff_of_true p.zero_mem q.zero_mem

end Pot

namespace Basin

variable (M : Basin F K) (hd : 0 < d) (i : B.Chart)
local notation "R" X:max => F (K.bat i ⊗ₒ X)
local notation "V" a:max => AF.seq (tLeft (K.bat i)) (STFun.toAF (eval F a))

def closeArr (g : Mor (win d (R X)) (win d (R Y))) : Mor (M.W.eval d X) (M.W.eval d Y) :=
  (M.hide hd i).map g

theorem close_graph (g : Mor (win d (R X)) (win d (R Y))) :
    M.close hd i ((V d).graphSb (X := X) (Y := Y) g) =
      (M.W.eval d).graphSb (M.closeArr hd i g) :=
  (M.hide hd i).graph g

theorem closeArr_tau (s) (X : N) : M.closeArr hd i (tau s (win d (R X))) = tau s _ := by
  apply (M.W.eval d).graphSb_le_graphSb.mp
  rw [← M.close_graph]
  exact (M.close_tg hd i s X).le

theorem closeArr_down (hc : 0 < c) (le : c ≤ d)
    (f : Mor (win d (R X)) (win d (R Y))) (g : Mor (win c (R X)) (win c (R Y)))
    (h : down (R X) le ≫ₐ g = f ≫ₐ down (R Y) le) :
    M.W.down le X ≫ₐ M.closeArr hc i g = M.closeArr hd i f ≫ₐ M.W.down le Y := by
  let a : AT (V d) (V c) := ⟨fun _ => down _ le, fun _ => (down_nat _ le).symm⟩
  let b : AT (M.W.eval d) (M.W.eval c) := ⟨_, fun f => M.W.down_nat le f⟩
  apply (b.graphSb_inc ..).mp
  rw [← M.close_graph, ← M.close_graph]
  change (M.W.down le _).push _ ≤ _
  rw [← M.close_push hc]
  exact (M.hide hc i).sb_le_sb.mpr ((a.graphSb_inc f g).mpr h)

/-- A closed through matrix from an FB arrow. -/
def closeMat (f : Mor (R X) (R Y)) : M.W.Mat X Y :=
  M.W.mkMat (fun d => if hd : 0 < d then M.closeArr hd i ((win d).map f) else 0) (by
    intro d c le
    rcases le_or_gt c 0 with h|h
    · exact ((M.zero h _).eq_to _).trans ((M.zero h _).eq_to _).symm
    · dsimp only
      rw [dite_eq_left h, dite_eq_left (h.trans_le le)]
      exact (M.closeArr_down (h.trans_le le) i h le _ _ (down_nat _ _)).symm)

theorem coeff_closeMat (f : Mor (R X) (R Y)) :
    M.W.coeff (M.closeMat i f) d = M.closeArr hd i ((win d).map f) := dite_eq_left hd

end Basin
end OAI.NumberTheory.Langlands.Low
