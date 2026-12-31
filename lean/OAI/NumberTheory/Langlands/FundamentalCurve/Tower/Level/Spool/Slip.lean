module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Craft
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength.Within.Distance
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Transverse

/-!
# Second latitude control by stamped mixed step
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spool

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K] {L : T.Level}
@[expose] public section

/-- The mixed denominator in a square frame. -/
structure Slip (X : L.Spool) (s : L.Z → Form X.gen) (S : Set L.Z)
    (F U : Pattern L.Z) (b : ℝ) : Prop where
  local_fee (z) : z ∉ S → ∃ c, L.transverse.Within (s z) X.h.form (.refl _) c
  mixed : ∃ (d : L.Z → Mor X.gen X.gen) (G : Form X.gen),
    X.Stamp F U d ∧
    ∀ z ∉ S, U z = 0 → ∀ i : IsoA _ _, i.hom = d z →
      L.transverse.Within G (s z) i (b * (z.scale + 1))

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spool
