module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Compress
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArrowWatch

/-!
# Passing strictness to ambient
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {L : T.Level} {X Y : B.R.NG} {f : Mor X Y}

theorem WireStrict.ambient (hf : L.WireStrict f) :
    (B.R.ofNG X).Strict (B.R.ofNG Y) (B.R.ng.map f) := by
  obtain ⟨g,h,rfl⟩ := hf
  exact (L.horiz false).realize.strict_arrow _ h

variable (L) [SecondCountableTopology T.K] [L.CoreScores]

theorem strict_ambient (hf : L.wires.score.Strict f) :
    (B.R.ofNG X).Strict (B.R.ofNG Y) (B.R.ng.map f) := by
  obtain ⟨g,-,rfl⟩ := hf.rat
  exact (L.horiz false).realize.strict_arrow _ ((L.strict_liftArrow g).mp hf)

theorem loss_invisible (hf : L.wires.score.Strict f) (x : Point B.R) :
    x ((B.R.ofNG X).domain (B.R.ofNG Y) (B.R.ng.map f)).quot = 0 :=
  ((L.strict_ambient hf).strictAt x).eq
