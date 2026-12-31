module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch.LatchStem
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch.LatchPeel
public import OAI.NumberTheory.Langlands.PointEval
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Layer bound by peeling -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch
open ArithmeticIntersections Arith
open scoped Ac

variable {C : Ac.{0}} [Tensor C]
variable {X Y W : C} {r : C → ℝ} {p : Mor (Y ⊗ₒ W) (X ⊗ₒ W)}
variable {R : Arith} [SlopeKit R] [EvalPointKit R] {v : Place R}

private theorem rank_factor {R' : Arith} (x : Point R') {X Y Z}
    (i : Mor X Y) (g : Mor Y Z) :
    (len _).rk (x.rep.F.map (i ≫ₐ g)) ≤ x Y := by
  rw [AF.map_seq, ← x.len_rep]
  exact ((len _).rk_seq_le_left _ _).trans ((len _).rk_le_tgt _)

private theorem slope_factor (h : Enters r p) (e : v.Eval)
    (j : TFun C R.C) [IsBundle (j W)]
    (hm : ∀ Z, e.point (j Z) = r Z) {D} {q : Mor (j X) D} (hq : q.Epic)
    {E} (i : Mor (j (Y ⊗ₒ W)) E) (g : Mor E (D ⊗ₒ j W)) (k : i ≫ₐ g = stem p j q)
    {t} (ht : 0 ≤ t) :
    min (e.slope D t) (r Y) ≤ e.slope E t := by
  obtain ⟨f,hf⟩ := peel_factor v t g
  have b := rank_factor e.point (i ≫ₐ (v.raise t E).factor) f
  rw [Mor.seq_assoc,hf,← Mor.seq_assoc,k,← stem_seq,
    stem_rank h _ _ hm (hq.seq (v.raise t D).factor_epic),
    e.point_apply, e.point_apply, peeled e _ ht, peeled e _ ht] at b
  exact b

theorem slope_range {S : Ac.{0}} [Tensor S] [Abel S]
    (h : Enters r p) (e : v.Eval) (j : TFun C S) (F : TFun S R.C)
    (right : F.toAF.RightExact) (hm : ∀ Z, e.point (F (j Z)) = r Z)
    (hw : IsBundle (F (j W)))
    {D} {q : Mor (j X) D} (hq : q.Epic) {t} (ht : 0 ≤ t) :
    min (e.slope (F D) t) (r Y) ≤ e.slope (F (stem p j q).range.obj) t := by
  have : IsBundle (j.seq F |>.toSTFun.toAF.obj W) := hw
  apply slope_factor h e (j.seq F) hm (right.map_epic hq)
    (F.map (stem p j q).factor) (F.map (stem p j q).range.incl ≫ₐ (F.mul _ _).inv) _ ht
  rw [stem_map, ← Mor.seq_assoc,← AF.map_seq, Mor.factor_incl]

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch

