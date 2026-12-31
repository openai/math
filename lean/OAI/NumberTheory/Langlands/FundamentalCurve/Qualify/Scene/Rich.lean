module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Debit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.OpenFrame
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Restriction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.OnCuts
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.Cases
import OAI.NumberTheory.Langlands.PrimeBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Stair

/-!
# Wide enough to ensure nonnegative debits
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


section

variable {R : Arith} {P : PrimePlaces R}
variable {L : ℝ} {t : Tape P L}

def rich (p : Nat.Primes) (I : Box L) : Gate L := ⟨I, I.age * logPrime p⟩

lemma rich_nonneg (p : Nat.Primes) (I : Box L) : 0 ≤ (rich p I).2 :=
  mul_nonneg I.pos.le (logPrime_pos _).le

lemma rich_debit (valid : t.Valid) {p} (hp : p ∈ t.uses) {I : Box L}
    {Y} (h : (slot t (rich p I)).Rational Y) : 0 ≤ debit _ Y := by
  let w := (rich p I).2
  have epic : (t.evG I w).Epic := valid.evG_epic hp le_rfl
  let X := (t.evG I w).pull Y
  have hx : (t.T w).Rational X := h.pull (t.T w) (t.ev I w)
  have hn := valid.neutral (rich_nonneg p I)
  refine le_trans ?_ (hx.deg_quot_le h epic rfl)
  exact sub_nonneg.mpr ((EReal.toReal_nonpos (hn.nonpos X)).trans hn.deg.ge)

lemma rich_deg (valid : t.Valid) {p} (hp : p ∈ t.uses) (I : Box L) :
    0 ≤ (slot t (rich p I)).deg := by
  have h := rich_debit valid hp (I := I) (Bundle.rational_bot _)
  rwa [debit, Bundle.rd, Bundle.d_bot, EReal.toReal_zero, sub_zero] at h

end

variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
variable {D : R.wires.SubRightAct (TimeGroup G)}
variable {C : R.N} {L : ℝ} {t : Tape P L} {v : Sight P D}

variable {s : Scene t C v} {W : R.N}
variable (s)
include s

lemma amp_valid (hw : (R.ofN W).rank = 1) : (amp t W C).Valid :=
  TapeMap.valid_amplify t (R.neutral_ofN _) (show 0 < (glass W C).rank by
    rw [s.glass_rank hw]; exact zero_lt_one) s.valid

lemma rich_out (hw : (R.ofN W).rank = 1)
    {p} (hp : p ∈ t.uses) {I : Box L}
    {Y} (h : (out t C (rich p I) W).Rational Y) :
    0 ≤ debit _ Y :=
  rich_debit (s.amp_valid hw) (p := p) hp (I := I) h

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene
