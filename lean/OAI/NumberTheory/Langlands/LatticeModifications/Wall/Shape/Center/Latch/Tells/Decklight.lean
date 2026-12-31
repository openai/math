module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch.Tells.Beacon
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sonar

/-! # Depth valuation even when snapping to one common peg -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch

variable {R : Roster} {S : Shape R} {c : S.Center} {T : Trait S} {n : ℕ+} {L : c.Latch T n}

open Classical in
lemma Tells.peg_read (r : L.Tells)
    {F : FieldOver R.toGround} (C : Scene S F)
    (t : Tag R.p F.K) (h : ∀ j, C.tag j = t)
    (a : unitBall F.K) (ha : a ≠ 0) (hat : C.At (fun _ => T.eval a c.peg))
    (x : C.Framed) (y : L.M.space F.ring)
    (hp : L.M.param.val y = (a : F.ring))
    (hy : (L.M.map.app y).2 = (S.forget le_top).app x.pilot.data)
    (w : unitBall F.K) (hw : L.cloak.e.ideal.val y = Ideal.span {(w : F.ring)}) :
    c.depth C t h (n * (-Real.log ‖a‖)) x.strings =
      if x.pilot.badge.White then -Real.log ‖w‖ else 0 := by
  rw [r.2] at hw
  let T' : Trait S := ⟨fun _ => T.q c.peg, fun _ => T.vanishes c.peg⟩
  apply c.depth_seiche T' n a C x t h hat ha w
  exact (c.pen_seiche T n a C x r.1 (L.M.map.app y) hp hy).symm.trans hw

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch
