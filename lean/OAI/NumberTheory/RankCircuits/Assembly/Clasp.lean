/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Bracket
public import OAI.NumberTheory.RankCircuits.Assembly.Toboggan

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096


omit [PlaceAPI]
variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} {k : ℝˢ}

def clasp (m : G.Mod k) (A B : V.Flag) :=
  A.shift (-k) m.neg ⊔ B ⊓ A.shift k m

lemma clasp_unit (m : G.Mod k) (A B : V.Flag) :
    (clasp m A B).unitPt = A.unitPt.grab B.unitPt (G.res k) := by
  rw [clasp,Flag.unitPt_sup,Flag.unitPt_inf,Flag.unitPt_shift,Flag.unitPt_shift,Scale.res_neg]
  rfl

lemma move_clasp (m : G.Mod k) (A B : V.Flag) (u : V.Aut) :
    u.move (clasp m A B) = clasp m (u.move A) (u.move B) := by simp [clasp]

lemma clasp_nudge (p : 0 ≤ k) (m : G.Mod k) (A B : V.Flag) :
    (clasp m A B).Nudged A k := by
  refine .of_shift (mk:=m) (sup_le (Flag.shift_mono le_rfl (by trop only [p])) inf_le_right) ?_
  have h : A.shift (-k) m.neg ≤ clasp m A B := le_sup_left
  simpa using Flag.shift_mono (ma:=m) (mb:=m) h le_rfl


lemma clasp_reserve (q : Strip) (d : Recipe) (u j : V.Aut) {K : ℝ} {ε : G.R}
    (m : G.Mod k) (hK : 1 ≤ K) (he : 0 < ε) (hp : 0 < G.res k)
    (ks : Capped (G.res k / ε) q.store)
    (X Y T B R : V.Flag)
    (y : Capped ((u.move Y).nd₁ (j.move Y)/ε) (K*d.η/Real.sqrt q.s))
    (t : Capped ((u.move T).nd₁ (j.move T)/ε) (K*d.η/Real.sqrt q.s))
    (step : Capped (X.nd T/ε) (2/Real.sqrt q.s))
    (f : B.Nudged R k) (near : R.nd (j.move Y) ≺ ε) :
    Capped ((((clasp m Y (u.symm.move B)).nd T ^ 2 - Y.nd X ^ 2) -
      (B.nd (j.move T) ^ 2 - (clasp m B (u.move Y)).nd (j.move X) ^ 2))/ε^2)
      (10*K*q.loss d) := by
  rw [← u.nd_move, ← u.nd_move Y X,move_clasp,Iso.move_symm_move]
  simp only [Flag.nd_def,clasp_unit]
  refine q.reserve d hK he hp.le ks _ _ _ _ (j.move Y).unitPt _ _ R.unitPt y t ?_ ?_ ?_ near ?_ ?_
  · rw [← Flag.nd_def,Iso.nd_move]
    exact step
  · rw [← Flag.unitPt_shift _ m]
    exact Flag.unitPt_mono (f.le_shift m)
  · rw [← Flag.unitPt_shift _ m]
    exact Flag.unitPt_mono (f.symm.le_shift m)
  · exact (u.nd_move Y X).trans (j.nd_move Y X).symm
  · exact (u.nd_move Y T).trans (j.nd_move Y T).symm
