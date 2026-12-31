module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Bobbin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Rebate
public import OAI.NumberTheory.Langlands.FundamentalCurve.BraidFee
public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.FullSampleBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Lip.KerLedger

/-!
# High credit via compact overlap.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {L : T.Level} {X : B.R.N}
variable [SecondCountableTopology T.K] [B.Valid] [T.Valid]
variable {q : LieQuotient T.K} {r : ℝ} {t : Tape B.P r}

namespace Bobbin

variable {l : t.Label q.G} {w : ℝ} {b : Bobbin L l w X}
variable {A C : L.Funnel X} {f g : Profile q.G}
variable [ResolutionAPI false] [LevelSourceAPI]

lemma turnIndex (ha : b.Inscribes f A) (h : L.LiftAction) (z : L.Z) :
    (A.turn z).index = b.cut (f.right (TimeGroup.map (projOfLE b.level) z)) := by
  rw [Lip.index_turn h,ha.index]
  have p := LevelSourceAPI.core_ker b.works b.nonneg f
  rcases b with ⟨le,hb,-,_,n,rfl⟩
  exact (L.eval_eq_act ..).trans
    ((sample_act_projOfLE le p.1 z).symm.trans (p.2 _))

variable [HaveBraidFee] [SetupPricesAPI]

public lemma credit {m : PrimeMotion B.P q.G} (s : l.RunSetup m)
    (ha : b.Inscribes f A) (hc : b.Inscribes g C) (ea : A.Epic)
    (h : L.LiftAction) (z : L.Z) {f'}
    (e : f.right (TimeGroup.map (projOfLE b.level) z) = f')
    (hf : l.RegularLSC f') (hg : l.RegularLSC g) (a : f' ⊓ g = 0)
    (hw : f'.mass + g.mass < w) :
    L.transverse.Credit (C.puff A z) (l.rebate f' g) := by
  let Y := (L.H.obj.map (C.puff A z)).range
  have y : l.Record w f' g ((L.horiz false).realize.c Y.quot) := by
    have d := C.overlap (A.turn z) (ea.send _)
    rw [turnIndex ha h z,hc.index,e] at d
    rcases b with ⟨_,_,_,_,n,rfl⟩
    exact d
  have v := HaveBraidFee.braidFee b.works (Tape.Label.okTogether s hf hg a hw)
  obtain ⟨i,q⟩ := v.zero L Y.quot y
  refine ⟨i,?_⟩
  rw [q, sub_zero, ← Tape.Label.record_rebate s hf hg a hw b.neutral y]
  exact ((L.horiz false).realize.deg_eq Y.quot).symm

end Bobbin
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
