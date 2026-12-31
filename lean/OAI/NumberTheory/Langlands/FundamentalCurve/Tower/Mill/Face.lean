module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Mill
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactHave
import OAI.NumberTheory.Langlands.InvoiceWatch
import OAI.NumberTheory.Langlands.Sb.SbPair
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Mill on the generic face
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Mill

open Level
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
  {L : T.Level} {q : LieQuotient T.K} {m : Mill q} {A C : Profile q.G}
  {X Y : B.R.NG} {i : Mor X m.wire} {p : Mor m.wire Y}
  (h : m.Provides L A C i p)

omit [B.R.NeutralTensor] [SecondCountableTopology T.K] in
lemma v_nonneg (m : Mill q) : 0 ≤ (B.R.ofNG m.V).rank := B.R.rank_nonneg _

omit [B.R.NeutralTensor] [SecondCountableTopology T.K] in
lemma mult_nonneg (m : Mill q) : 0 ≤ m.mult :=
  mul_nonneg m.works.tape.mult_pos.le m.v_nonneg

omit [SecondCountableTopology T.K] in
lemma len_wire (m : Mill q) :
    len B.R.G (B.R.ng m.wire) = m.mult * m.w := by
  have t : (m.t.T m.w).rank = _ := m.works.tape.rank m.hw
  calc
    _ = (m.t.T m.w).rank * (B.R.ofNG m.V).rank := len_tObj (m.t.T _).gen _
    _ = _ := by rw [t]; unfold mult; ring

variable [HaveLevelContact] [B.Valid] [T.Valid]

lemma kernel_length (m : Mill q) (fit : A.mass ≤ m.w) :
    (len B.R.G).sb (m.kernel A) = m.mult * (m.w - A.mass) := by
  have rk0 : rk (m.l.kernel m.w A) = m.t.mult * (m.w - A.mass) := by
    have e := m.works.rankedPackets.codim m.w m.hw A
    rw [min_eq_right fit, m.works.tape.rank m.hw] at e
    linarith only [e]
  unfold kernel
  rw [Sb.tensor_top]
  have e := (Sb.pair (m.t.T m.w).gen (B.R.ofNG m.V).gen).rk_left (m.l.kernel m.w A)
  rw [rk0] at e
  have top : rk (⊤ : (B.R.ofNG m.V).Cut) = (B.R.ofNG m.V).rank := (len B.R.G).sb_top _
  rw [top] at e
  refine e.trans ?_
  unfold mult
  ring

lemma Into.source (hi : m.Into L C i) :
    L.wires.size X = m.mult * (m.w - C.mass) := by
  rw [← hi.firm.rank]
  change (len B.R.G).sb (B.R.ng.map i).range = _
  rw [hi.image]
  exact m.kernel_length hi.fits

lemma Onto.target (hp : m.Onto L A p) :
    L.wires.size Y = m.mult * A.mass := by
  have e := (len B.R.G).ker_add_rk (B.R.ng.map p)
  erw [hp.ker, m.kernel_length hp.fits, m.len_wire] at e
  rw [← hp.firm.rank]
  change (len B.R.G).rk (B.R.ng.map p) = _
  linarith only [e]

lemma kernel_antitone (m : Mill q) : Antitone m.kernel := by
  intro A C le
  unfold kernel
  rw [Sb.tensor_top, Sb.tensor_top]
  exact (tRight _).sub_mono (m.works.rankedPackets.anti m.w m.hw le)

lemma kernel_sup_top (m : Mill q)
    (hw : A.mass + C.mass ≤ m.w)
    (hd : Disjoint (Function.support A) (Function.support C)) :
    m.kernel A ⊔ m.kernel C = ⊤ := by
  unfold kernel
  rw [Sb.tensor_top, Sb.tensor_top]
  change (Sb.pair _ _).left _ ⊔ (Sb.pair _ _).left _ = _
  rw [← map_sup, m.works.rankedPackets.sup_top hd hw, map_top]

namespace Provides

include h
lemma seq_zero (le : A ≤ C) : i ≫ₐ p = 0 := by
  suffices B.R.ng.map i ≫ₐ B.R.ng.map p = 0 from this
  rw [← Mor.range_le_ker_iff]
  erw [h.into.image, h.onto.ker]
  exact m.kernel_antitone le

lemma seq_rank (hw : A.mass + C.mass ≤ m.w)
    (hd : Disjoint (Function.support A) (Function.support C)) :
    L.wires.score.rank (i ≫ₐ p) = L.wires.size Y := by
  have e := (len B.R.G).invoice (B.R.ng.map i) (B.R.ng.map p)
  erw [h.into.image, h.onto.ker, sup_comm, m.kernel_sup_top hw hd, Length.sb_top, sub_self] at e
  rw [← h.onto.firm.rank]
  exact (sub_eq_zero.mp e).symm
