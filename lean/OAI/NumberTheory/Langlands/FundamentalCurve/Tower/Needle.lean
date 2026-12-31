module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactHave
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Lie prime contacts at the basic period and its inverse
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Arith _root_.MeasureTheory _root_.Filter TimeGroup
open scoped Ac

variable [HaveContact] {B : Base} [B.Valid] {T : Tower B} [T.Valid]

@[instance_reducible]
def Level.primeContact (L : T.Level) (p) (e : B.P.Eval p) : Measure L.Z :=
  L.contact (L.compactPt (some p) e)

theorem Level.IsTape.overlapLaw_prime {r : ℝ} {t : Tape B.P r}
    {L : T.Level} {l : t.Label L.K} (hl : L.IsTape l) (p) (e : B.P.Eval p) :
    Contact.OverlapLaw (L.primeContact p e) t.mult
      (Place.Eval.tapeOverlap e (B.prime p).canSpec l) :=
  hl.contactLaws.overlapLaw (some p) e

def Needle (T : Tower B) [T.Valid] : Prop :=
  ∀ (q : LieQuotient T.K), ∀ᶠ p in cofinite, ∀ e : B.P.Eval p,
    (Level.lie q).primeContact p e {(T.motion q).alpha p e} = ENNReal.ofReal (logPrime p) ∧
    (Level.lie q).primeContact p e {((T.motion q).alpha p e)⁻¹} = ENNReal.ofReal (deltaPrime p)


theorem Needle.pull (h : Needle T) (q : LieQuotient T.K) :
    ∀ᶠ p in cofinite, ∀ e : B.P.Eval p,
      (Level.full : T.Level).primeContact p e
        (TimeGroup.map q.proj ⁻¹' {((T.motion q).alpha p e)⁻¹}) =
        ENNReal.ofReal (deltaPrime p) := by
  filter_upwards [h q] with p hp e
  have hn : 1 ≠ ((T.motion q).alpha p e)⁻¹ := by
    rw [Ne, eq_comm, inv_eq_one]
    intro he
    exact (logPrime_pos p).ne' (congrArg (fun x => x.1.toAdd) he)
  have hh := (hp e).2
  erw [Level.primeContact, Level.contact_map (Level.lie q).le_full,
    mapOffOne_apply (by fun_prop) (measurableSet_singleton _) hn] at hh
  exact hh
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
