module

public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.PictureRectangle
public import OAI.NumberTheory.Langlands.LatticeModifications.DayKit.Kit
public import OAI.NumberTheory.Langlands.LatticeModifications.Headliner
import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.SessionClosure
import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.ShellClosure
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure

/-!
# Reframing pressure poses

The actual lattice offer at a pose doesn't change (as far as
the rectangle is concerned; for price invariance also see
`PicturePrice`). Here we activate this check at the same
scope as the main pressure theorem.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots

open ArithmeticIntersections Arith Duration

variable [DayKit] {B : Base} [B.Valid] [SlopeTensor B.R]
  {P : PlaceTower} {K : LabelKit} {R : RateAtlas K} {f : Festival B P R}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type}
  (r : Station I l y) (a : Badges)

public theorem picture_rectangle (h : f.Headliner)
    (d : I → Badge → ℝ) (i : I)
    (st : (r.s i).Strict p (fun z => (y z).order) a)
    (hd : ∀ b ∈ a, 0 ≤ d i b)
    {x x' : r.poses a i} (e : Reframe x x') :
    rectangle f r a d i x = rectangle f r a d i x' := by
  have := haveTrajectory
  have := ShellProof.shellAPI
  obtain ⟨cen, -⟩ := sessions h S p
  exact rectangle_reframe f (h.ready p).calibrated.choir d i st hd e

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
