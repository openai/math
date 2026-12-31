module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cloak.Daylight
public import OAI.NumberTheory.Langlands.AG.Chern
public import OAI.NumberTheory.Langlands.AG.Excess
import OAI.NumberTheory.Langlands.AG.Peak

/-! # Peak consequence of joint calibration -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cloak

open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R} {T : Trait S} {n : ℕ+} {l m : ℕ}
    {M : Model (Layer.plain S l) T}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  [ChernAPI R.k] [NeZero l]
  {B : Cloak M n} {H : B.Hinge}

lemma Daylight.peak (L : Daylight H m) (pos : 0 < m)
    (P : Op H.c) (Q : Op H.p) (proj : Q.ProjLaw B.ray (m+1))
    (c : ℕ → A H.C) (unit : c 0 = 1)
    (u : QIdeal.Stamp B.S.space) (h : u.ideal = B.e.ideal.pull (B.s ≫ M.spIncl))
    (excess :
      P.base L.sq.flip =
      Op.capOut (A.excess (H.dq ≫ H.p) (A.pull H.ds (c1 u.L)) c m)
        H.ds (eulerAt u.sec H.ds)) :
    ((S.atlasOp l).thenAs (P.thenAs Q L.base)
      (show _ = toPt _ from rfl)).eval (ptClass R.k) = ECy.eval (𝟙 _) L.y := by
  have := L.atlas
  have := L.strict.rep.source
  have := L.center.rep.source
  have := L.bubble.rep.source
  have := L.spokes.rep.source
  have rm : BRep B.Q.map := L.base ▸ (L.bubble.comp L.center).rep
  rw [Op.thenAs_eval _ _ _ rm,Op.thenAs_eval _ _ _ L.bubble.rep, ← L.mass,
    Op.eval_push_base _ L.strict L.sq.flip,excess,(L.joint u h).1]
  have e (δ : A H.D) :
      (Op.capOut δ H.ds (eulerAt u.sec H.ds)).eval L.x = A.cap (𝟙 _) δ L.z := by
    rw [← (L.joint u h).2]
    exact Op.capOut_act _ (L.center.rep.base L.sq.flip) _ _ _
  rw [e]
  exact proj.peak pos (c1_degree _) unit L.spokes L.grade_y L.bound L.cut

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cloak
