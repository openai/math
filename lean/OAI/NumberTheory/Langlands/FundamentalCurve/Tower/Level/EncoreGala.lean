module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.StageBooking

/-!
# The full gala criterion
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections ED HeckeLFunctions Align
open scoped InnerProductSpace PTensor
open Filter

variable [Division] [HaveHeightSpectrum]
variable {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]
variable [SecondCountableTopology T.K]

attribute [local instance low] InnerProductSpace.complexToReal

variable {L M : T.Level}
@[expose] public section

def Flash {G : Type} [Group G] [TopologicalSpace G] (b : Pattern (TimeGroup G)) : Prop :=
  ∃ s : ℝ, ∀ x ∈ b.carrier, x.1.toAdd ∈ Set.Ioo s (s + 1/50)

/-- Mixed attainment test data for any short matched tensor. -/
class Gala (L : T.Level) : Prop where
  plays (p : Nat.Primes) {a b c : Pattern L.Z}
      (ha : a.IsProfile) (hb : b.IsProfile) (hc : c.IsProfile)
      (ab : a.Margin b) (bc : b.Margin c) (short : Flash b)
      {S} (s : c.carrier ⊆ S)
      {t} (pay : L.Pays t b.toProfile)
      (f : L.Z) {ε} (e : 0 < ε) :
    L.Fest L.seat S a c (L.note p b.toProfile.mass) (L.note p ε) f t ε

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
