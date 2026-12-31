module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.White
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Depth
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cloak
public import OAI.NumberTheory.Langlands.LatticeModifications.ClassicalPilot

/-!
# A model of the mosaic coupon divisor

At a sufficiently high level and above the plain matrices. Its two
adorned parts are the closure of the non-center and an exceptional
projective bundle (S and Q respectively). A cap n is fixed here.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

open AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R} (c : S.Center)

open Classical in
structure Latch (T : Trait S) (n : ℕ+) where
  level : ℕ
  pos : 1 ≤ level
  M : Model (.plain S level) T
  pol : M.Polarized
  cloak : Cloak M n
  basic {x : S.atlas ⊤ R.home}
    (h : (S.forget le_top).app x ∈ Set.range cloak.Q.map.app) :
    ∃ b : Badge S R.home, b.data = x ∧ b.White
  badge (b : Badge S R.home) (h : b.low level ∈ Set.range cloak.Q.map.app) :
    ∃ j : R.JAll, (j • b).White
  read {F : FieldOver R.toGround} (C : Scene S F)
    (t : Tag R.p F.K) (h : ∀ j, C.tag j = t)
    (a : unitBall F.K) (ha : a ≠ 0) (hs : ‖a‖ < 1) (hat : C.At (T.eval a))
    (x : C.Framed) (y : M.space F.ring)
    (hp : M.param.val y = (a : F.ring))
    (hy : (M.map.app y).2 = (S.forget le_top).app x.pilot.data)
    (w : unitBall F.K) (hw : cloak.e.ideal.val y = Ideal.span {(w : F.ring)}) :
    c.depth C t h (n * (-Real.log ‖a‖)) x.strings =
      if x.pilot.badge.White then -Real.log ‖w‖ else 0

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
