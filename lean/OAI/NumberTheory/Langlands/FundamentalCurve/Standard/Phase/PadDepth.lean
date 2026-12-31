module

public import OAI.NumberTheory.Langlands.FundamentalCurve.OrbitsCompactAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Rig
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Camera
public import OAI.NumberTheory.Langlands.FundamentalCurve.WindowDepth
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.SpotShift
import OAI.NumberTheory.Langlands.LWireBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrictBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.GraphRat

/-!
# Depth of a padded arrow
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open ArithmeticIntersections Arith Tower
open scoped Ac

section

variable {S : Arith} [S.Spot] {v : Arith.Place S} (e : v.Eval)

lemma rise {A B : S.Bundle} {i : IsoA A.gen B.gen}
    (a : 0 ≤ e.depth A B i.hom) (b : 0 ≤ e.depth B A i.inv) (f) :
    e.depth A A f ≤ e.depth B B (stroke i i f) :=
  le_trans (le_add_of_nonneg_left b)
    (le_trans (add_le_add le_rfl ((le_add_of_nonneg_right a).trans (e.spot.depth_seq ..)))
      (e.spot.depth_seq ..))

lemma ascendGen {A B : S.Bundle} (k : IsoA A.obj B.obj) (f) :
    e.depth A A f ≤ e.depth B B (stroke (A.mapIso B k) (A.mapIso B k) f) :=
  rise e (e.spot.strict_iff.mp (e.spot.strict_integral (A.integral_map B k.hom)))
    (e.spot.strict_iff.mp (e.spot.strict_integral (B.integral_map A k.inv))) f

variable {R : Arith} (m : Map R S) {A : R.Bundle}

lemma deepen_tensor (Z : R.Bundle) {f : Mor A.gen A.gen} {b : ℝ}
    (h : b ≤ e.depth (m.bundle A) (m.bundle A) (m.g.map f)) :
    b ≤ e.depth (m.bundle (A.tensor Z)) (m.bundle (A.tensor Z)) (m.g.map (f ▷ₐ Z.gen)) := by
  have p := knot_patch m.toTMap f (aid Z.gen)
  rw [AF.map_aid] at p
  rw [p.mono (stitch ..)]
  have r : 0 ≤ e.depth (m.bundle Z) (m.bundle Z) (aid _) := e.depth_aid_nonneg _
  have k : b ≤ e.depth ((m.bundle A).tensor (m.bundle Z))
      ((m.bundle A).tensor (m.bundle Z)) (m.g.map f ▷ₐ (m.bundle Z).gen) := by
    rw [e.spot.depth_tensor
      (ne_bot_of_le_ne_bot (by simp) h) (ne_bot_of_le_ne_bot (by simp) r)]
    exact h.trans (le_add_of_nonneg_right r)
  exact k.trans (ascendGen e (S.obj.iso (m.bundleT.mul A Z)) _)

end

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
    {L : T.Level} [L.CoreScores] [L.CompactLaws] [L.WindowDepth] [B.R.Spot]

lemma deepen {A : L.H.Bundle} (Z : L.H.Bundle) {w : B.pool.Word}
    (c : Camera L (A.tensor Z) w)
    (i : (A.tensor Z).StrictIso _ c.arrow)
    {f} (r : A.Rat A f) (x : L.CompactPt) {b : ℝ}
    (h : b ≤ x.depth A A f) :
    b ≤ L.score.depth x.pt (c.see (f ▷ₐ Z.gen)) := by
  let g := f ▷ₐ Z.gen
  let t := c.showOnWire g
  have a : L.wires.score.rat (L.liftArrow t) :=
    ⟨_, i.inv.rat.seq ((r.tensor Z.rat_aid).seq i.hom.rat), rfl⟩
  refine le_trans ?_ ((L.frame_good.pres w).depth x.pt a).ge
  rw [L.depth_eval a x x.eval x.tangent_eval]
  let m := (L.horiz false).realize
  let A' := A.tensor Z
  have k : b ≤ x.depth A' A' g := deepen_tensor x.eval m.toMap Z h
  let i' := m.g.iso c.arrow
  have eq : m.g.map t = stroke i' i' (m.g.map g) := by
    rw [show t = c.arrow.inv ≫ₐ g ≫ₐ c.arrow.hom by rfl,AF.map_seq,AF.map_seq]
    rfl
  let W := L.wire w.baseObj
  have d : b ≤ x.depth W W t := by
    change ↑b ≤ x.eval.depth (m.bundle W) (m.bundle W) (m.g.map t)
    rw [eq]
    exact k.trans (rise x.eval (A := m.bundle A') (B := m.bundle W) (i := i')
      (x.strictAt_iff _ |>.mp (i.hom.strictAt _))
      (x.strictAt_iff _ |>.mp (i.inv.strictAt _)) _)
  exact d.trans (ascendGen x.eval (A := m.bundle W) (B := B.R.ofNG w.baseObj) (m.ciso w.baseObj) _)

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
