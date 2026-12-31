module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RibbonFamily.Tax

/-!
The tax restricts to the needed height fiber by fiber.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory Filter AG Space

variable {R : Roster} {S : Shape R}

namespace RibbonFamily

open Layer

namespace Tax
variable {l : ℕ} {Z : Set (Strip S l).Pt}
  {I : QIdeal (Oplus S l).space} (t : Tax Z I) (x : S.atlas l R.home)
include t

set_option backward.isDefEq.respectTransparency.types false in
lemma cut : (charge I x).vanishing =
    ((plain S l).param 0).sec.zeroSet ∩
      ptMap (plain S l).base ⁻¹' (ptMap (insertLeft x _) ⁻¹' Z) := by
  rw [charge, QIdeal.vanishing_pull, t.vanishing]
  ext p
  induction p with | point _ y q =>
  simp only [Set.mem_preimage,Set.mem_inter_iff,ptMap_point,Parameter.point_zeroSet]
  rfl

lemma vertical : (charge I x).vanishing ⊆ ((plain S l).param 0).sec.zeroSet :=
  (t.cut x).le.trans Set.inter_subset_left

lemma support (h : Border Z) (b : Badge S R.home) (V : ValEnv R.k) (y) (hy)
    (e : bill I (b.low l) V ⟨y,hy⟩ ≠ 0) :
    ptMap (plain S l).base (V.center y) ∈ b.shade l := by
  have g : V.center y ∈ (charge I (b.low l)).vanishing :=
    by_contra fun n => e
      ((VHeight.ofIdeal_zero_iff (t.fg.pull _) (t.vertical _) V y hy).mpr n)
  erw [t.cut,h.fiber] at g
  exact g.2

lemma nudges {F : FieldOver R.toGround} (z : unitBall F.K) :
    AtNudge z (bill I x) (thin S) 0 := by
  intro y _ e a ha _ _
  exact congrArg F.naturalEnv.vIdeal (t.nudge ((insertLeft x _).app y) e a ha)

lemma build [HeightIdealAPI R.k] [BuildAPI R] (v : (plain S l).Valid)
    {F : FieldOver R.toGround} {z : unitBall F.K} (hne : z ≠ 0) (hs : ‖z‖ < 1) :
    ∃ M : Model (plain S l) 0, M.Nice ∧ M.Loose (thin S) ∧
      ∃ d, M.Captures (bill I x) d ∧ M.Yielding d :=
  BuildAPI.build v (VHeight.ofIdeal_verdant v.charted (t.fg.pull _) (t.vertical x))
    hne hs (t.nudges x z)

end Tax

end RibbonFamily

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
