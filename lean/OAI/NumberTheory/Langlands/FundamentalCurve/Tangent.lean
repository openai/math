module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowAPI
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.Wsp
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shield
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.LiftAction
import OAI.NumberTheory.Langlands.FundamentalCurve.Point.PointArrow
import OAI.NumberTheory.Langlands.InvoiceWatch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedEmb
import OAI.NumberTheory.Langlands.WireSys.Emb.Emb
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Stability
import OAI.NumberTheory.Langlands.FundamentalCurve.WireBasic

/-!
# Tangent invoice by the specialized gap
-/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

theorem Point.invoice {R : Arith} (x : Point R) {A B C : R.Bundle}
    {i : Mor A.gen B.gen} {p : Mor B.gen C.gen}
    (hi : A.StrictAt B x i) (hp : B.StrictAt C x p)
    (ri : A.obsRank B x i = (len _).rk i)
    (rp : B.obsRank C x p = (len _).rk p) :
    A.obsRank C x (i ≫ₐ p) = x.spGap B i.range p.ker := by
  have scale : x.rep.watch.scale = 1 := rfl
  have e := x.rep.watch.invoice (x.watch_strict hi) (x.watch_strict hp)
    (by rw [scale, one_mul, x.watch_read]; exact ri)
    (by rw [scale, one_mul, x.watch_read]; exact rp)
  rw [watch_read, rp] at e
  have n : rk p.ker + (len _).rk p = B.rank := (len _).ker_add_rk p
  rw [x.spGap_formula (Watch.range_rat hi.rat) hp.rat.ker]
  linarith only [e, n]

namespace Tower.Level

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {L : T.Level} {X P Y : B.R.NG}

theorem descend_of_liftCut (laws : L.D.WspLaws)
    {S : (L.wire X).Cut} {A : (B.R.ofNG X).Cut} (h : L.D.sub.mem (X := X) A)
    (e : L.liftCut S = A) :
    L.D.descend (X := X) A = S := by
  have inj : Function.Injective (L.liftCut (X := X)) :=
    (L.horiz false).realize.emb.injective
  exact inj ((laws.descend_spec h).trans e.symm)

variable [SecondCountableTopology T.K] [L.CoreScores]

private theorem stays {v : ℝ} {f : Mor (L.wire X).gen (L.wire Y).gen}
    (hf : L.wires.score.Steady v (L.liftArrow f)) (x : L.Pt) :
    (L.wire X).StrictAt (L.wire Y) x f ∧
    (L.wire X).obsRank (L.wire Y) x f = (len _).rk f := by
  have h := (L.strict_liftArrow _).mp hf.strict
  refine ⟨h.strictAt x, ?_⟩
  rw [← L.q0_liftArrow h.rat, hf.q, ← hf.rank]
  exact L.liftArrow_rank _

set_option backward.isDefEq.respectTransparency.types false in
theorem q_seq_wsp (laws : L.D.WspLaws)
    {u v : ℝ} {i : Mor X P} {p : Mor P Y}
    (hi : L.wires.score.Steady u i) (hp : L.wires.score.Steady v p)
    {A C : (B.R.ofNG P).Cut} (mr : L.D.sub.mem (X := P) A) (mk : L.D.sub.mem (X := P) C)
    (er : (B.R.ng.map i).range = A) (ek : (B.R.ng.map p).ker = C)
    (x : L.Pt) :
    L.wires.score.q x 0 (i ≫ₐ p) = gap (L.D.wsp x (X := P) A) (L.D.wsp x C) := by
  obtain ⟨i, -, rfl⟩ := hi.strict.rat
  obtain ⟨p, -, rfl⟩ := hp.strict.rat
  have hs := hi.strict.seq hp.strict
  rw [← L.liftArrow_seq] at hs ⊢
  rw [L.q0_liftArrow ((L.strict_liftArrow _).mp hs).rat, laws.wsp_gap x mr mk]
  obtain ⟨si, ri⟩ := stays hi x
  obtain ⟨sp, rp⟩ := stays hp x
  change _ = x.toPoint.spGap (L.wire P) (L.D.descend A) (L.D.descend C)
  rw [descend_of_liftCut laws mr ((L.liftCut_range _).trans er),
      descend_of_liftCut laws mk ((L.liftCut_ker _).trans ek)]
  exact x.toPoint.invoice si sp ri rp

set_option backward.isDefEq.respectTransparency.types false in
theorem q_seq_of_wsp_sup (laws : L.D.WspLaws)
    {u v : ℝ} {i : Mor X P} {p : Mor P Y}
    (hi : L.wires.score.Steady u i) (hp : L.wires.score.Steady v p)
    {A C : (B.R.ofNG P).Cut} (mr : L.D.sub.mem (X := P) A) (mk : L.D.sub.mem (X := P) C)
    (er : (B.R.ng.map i).range = A) (ek : (B.R.ng.map p).ker = C) (x : L.Pt)
    (h : L.D.wsp x (X := P) A ⊔ L.D.wsp x C = ⊤) :
    L.wires.score.q x 0 (i ≫ₐ p) = v := by
  rw [q_seq_wsp laws hi hp mr mk er ek x, gap_eq, h, laws.wsp_rank x mk,
    ← ek, ← hp.rank, sub_eq_iff_eq_add']
  exact ((len _).sb_top _).trans ((len _).ker_add_rk (B.R.ng.map p)).symm

end Tower.Level
end OAI.NumberTheory.Langlands.FundamentalCurve
