module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung.LesseeTick
public import OAI.NumberTheory.Langlands.FundamentalCurve.Debit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SquareRank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber

/-! # Debit on wires -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
variable (L : T.Level) {X Y Z : B.R.NG} {f : Mor X X}

private abbrev fee (p : L.Pt) (f : Mor X X) := p (due L f)

omit [SecondCountableTopology T.K] in
private theorem calc_fee (p : L.Pt) (u : Mor (W L X).gen (W L X).gen) :
    fee L p (L.liftArrow u) = (W L X).obsDefect (W L X) p u := by
  unfold fee due cut
  rw [L.down_liftArrow]
  rfl


theorem debit [L.CoreScores] : L.wires.HasDebit := by
  refine ⟨fee L,?_⟩
  constructor
  · intro p _ _ _
    exact p.toPoint.nonneg _
  · intro _ x _
    exact (Point.continuous_apply (due L x)).comp WireSys.SubRightAct.Pt.continuous_toPoint
  · rintro p X _ ⟨u,h,rfl⟩
    rw [calc_fee,L.strictAt_liftArrow]
    exact ⟨fun k => k.eq, fun k => ⟨h,k⟩⟩
  · rintro p X _ g hg ⟨u,h,rfl⟩
    obtain ⟨v,k,rfl⟩ := hg.rat
    rw [L.strictAt_liftArrow] at hg
    rw [calc_fee,← L.liftArrow_sub,rank_lift]
    have d := p.toPoint.probe
    have r := h.add k.neg
    rw [← sub_eq_add_neg] at r
    have a := d.defect_add r k
    have b := d.defect_le r
    rw [hg.eq, sub_add_cancel, add_zero] at a
    rw [one_mul] at b
    exact a.trans b
  · intro p X Y _ _ hx hy
    exact (p.toPoint.iso (due_bip hx hy).some).trans (p.toPoint.bip ..)
  · intro p X Y e x he hx
    exact p.toPoint.iso (due_conj hx e he).some
  · rintro p X _ ⟨u,h,rfl⟩ Y
    change L.Pt at p
    have k := rat_tensor ((rat_lift L _).mpr h) (clear_id L Y).rat
    rw [← L.liftArrow_aid Y, ← L.liftArrow_tensor, rat_lift] at k
    change fee L p (L.liftArrow u ⊗ₐ aid Y) = _ * room L Y
    rw [← L.liftArrow_aid Y, ← L.liftArrow_tensor, calc_fee, calc_fee]
    let a := L.wireMul X Y
    rw [((h.wr (W L Y)).square_obs k (L.H.obj.iso a) (L.H.obj.iso a)
       ((L.H.gen.iso a).hom_inv_seq _) p p.toPoint.iso).1,
       p.toPoint.spectator.defect_wr p.toPoint.read h,
       ← Bundle.rank_eq_rk,wire_space]

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung
