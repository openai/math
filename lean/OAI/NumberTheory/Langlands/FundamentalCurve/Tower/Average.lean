module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Lie
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Aggregate
public import OAI.NumberTheory.Langlands.FundamentalCurve.Length
import OAI.NumberTheory.Langlands.OverlapExt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SizeBasic
import OAI.NumberTheory.Langlands.Profile.InteractionLemmas
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProjBasic

/-!
# Average of contacts on Lie quotients

Splitting at wandering points annihilates horizontal braid loss in
tangent length. This implies residual (off compact places) loss of
the tensor square vanishes. By the ideal contact theory it follows
that contact ideals have zero residual. Reading their mass then gives
the sum-of-contacts identity.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open Level ArithmeticIntersections Arith Set _root_.MeasureTheory Function Contact
open scoped Ac ENNReal

variable [HavePointCore] {B : Base} [B.Valid] [SlopeTensor B.R]
  {T : Tower B} [T.Valid]

private theorem residual_zero [HaveCompact] [TotalKit B.R]
    {L : T.Level} {r} {t : Tape B.P r} {l : t.Label L.K}
    {w} {A E} {M} [IsTorsion M]
    (pk : L.PacketLaws l) (hi : L.DepthInputs l)
    (hb : l.BraidOK w 0 A E) (hd : Disjoint (tsupport A) (tsupport E))
    (hM : l.Record w A E M) :
    residual B.compact (M ⊗ₒ M) = 0 := by
  have hr := (isBoundedSize_residual (HaveCompact.coprime B)).toIsTorsionSize
  obtain ⟨ha,he⟩ := Tape.Label.broadOK_pair hb
  obtain ⟨X,hX⟩ := hi.records ha he
  have := hX.torsion pk.toRankedPackets hb
  let F := (L.horiz false).realize
  let i : IsoA M (F.c X) := hM.iso.some.trans hX.record.iso.some.symm
  refine le_antisymm ?_ (hr.nonneg _)
  rw [hr.iso ((i.tensor i).trans (F.tc.mul X X)), Arith.residual,
    show B.R.deg (F.c (X ⊗ₒ X)) = L.H.deg _ from F.deg_eq _]
  by_contra! hpos
  obtain ⟨x,hx,hpos⟩ := L.exists_wandering_of_residual_pos hpos
  have hw : A.mass + E.mass ≤ w := by simpa [Profile.mass_add, add_comm] using hb.broad.le
  have heq := pk.split x hw (by
    apply disjoint_left.mpr
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
    change (v : L.Z) • x = (u : L.Z) • x at he
    have hh := L.wandering hx (u⁻¹*v) (by rw [mul_smul, he, inv_smul_smul])
    obtain rfl := inv_mul_eq_one.mp hh
    exact disjoint_left.mp hd (subset_tsupport _ hu) (subset_tsupport _ hv))
  change 0 < x.toPoint X at hpos
  rw [hX.tan, tanOverlap, heq, Sb.rk_top] at hpos
  exact (sub_self _).not_gt hpos

variable [LieTools] [ContactTheory] [HaveAtlas]

private theorem residual_ideal [TotalKit B.R] (q : LieQuotient T.K) {b : Profile q.G}
    (hb : b.ContactTest) :
    residual B.compact ((T.motion q).contactIdeal b).quot = 0 := by
  obtain ⟨a,_,_⟩ := HaveAtlas.valid T
  have hl := a.proj_isTape (lie q)
  have h := (contactLaw (T.isLevel q)).braid hl.speaks
  apply h.detects (isBoundedSize_residual (HaveCompact.coprime B)).toIsTorsionSize _ hb
  intro w A E he _ _ hd
  have := h.torsion he
  have hi := LieTools.lie hl
  exact residual_zero (Windows.packet hl) hi he hd (h.record_braid hi.toDepthInputs he)

variable [HaveSC] [RankQuotients.{0}] [EvalRank] [ChamberGrade] [TotalOnKit B.R]

private theorem fee_eq (q : LieQuotient T.K) [(lie q).ContactLaws] {b : Profile q.G}
    (hb : b.ContactTest) :
    b.fee (T.motion q).intensity = b.fee (lie q).contactSum := by
  have hc := contactLaw (T.isLevel q)
  let X := ((T.motion q).contactIdeal b).quot
  have : IsTorsion X := hc.torsion _
  rw [b.fee_eq (hc.cone hb).integrable, ← hc.ideal.mass (hc.cone hb)]
  have he : B.R.deg X = ∑' v, (B.compact v).total X :=
    sub_eq_zero.mp (residual_ideal q hb)
  change ENNReal.ofReal (B.R.deg X) = _
  rw [he, ENNReal.ofReal_tsum_of_nonneg
    (fun v => ((B.compact v).isBoundedSize_total).nonneg X)
    (summable_total (HaveCompact.coprime B) X)]
  refine Eq.trans ?_ ((lie q).lintegral_contactSum_eval b.measurable.ennreal_ofReal).symm
  apply tsum_congr
  intro v
  rw [← (B.compact v).totalOn_univ, ← (B.compact v).lintegral_loss,
    HaveCompact.weight B, ENNReal.ofReal_one, one_mul, Measure.restrict_univ]
  exact lintegral_congr (fun e => ((reads_contact q v e).reads hb).symm)

theorem intensity_eq (q : LieQuotient T.K) [(lie q).ContactLaws] :
    (T.motion q).intensity = (lie q).contactSum := by
  apply (contactLaw (T.isLevel q)).finite.ext_crossing (lie q).contactSum_one
  intro A E hd
  exact fee_eq q ⟨A.continuous_crossing E, A.one_notMem_tsupport_interaction E hd⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
