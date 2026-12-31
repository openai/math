module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Companion
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.SlopeCode
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.SampleAction
import OAI.NumberTheory.Langlands.ResolutionLift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SubSat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic

/-! # Padding material -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Voucher

open ArithmeticIntersections Arith Jet
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.Ambient]
variable {l : t.Label G} {m : PrimeMotion P G}
local notation "S" => m.D.sub.stage false
local notation "J" => m.atSlot false l

variable {k : Kit l m}
variable {X Y : m.H.Bundle}

namespace Cert

private lemma trim (q : Cert k Y) {f : Mor X.obj Y.obj} (hf : f.SatMono) :
    ∃ r : Cert k X, ∀ w, r.err w = q.err w := by
  obtain ⟨s,-,hs⟩ := q.base.slice X hf
  let r : Cert k X := ⟨q.wire,s⟩
  refine ⟨r,fun w => ?_⟩
  have e : r.here.gen.lo = q.here.gen.lo := by
    rw [r.here_lo, q.here_lo]
    change (down m).cut (s.gen.pull ⊥) = _
    rw [hs, Mor.push_bot]
    rfl
  have e' : r.here.rat_lo.subbundle.obj = q.here.rat_lo.subbundle.obj :=
    congrArg (fun u => (q.C.sat u).obj) e
  apply Bundle.dNeg_iso
  exact r.here.loIso.symm.trans ((IsoA.ofEq e').trans q.here.loIso)

end Cert

structure Cushion (k : Kit l m) (b ε : ℝ) where
  bundle : m.H.Bundle
  rank : |1 - ((down m).bundle bundle).rank| < ε
  dAbs : ((down m).bundle bundle).dAbs (-b) < ε
  adjust {X : m.H.Bundle} (q : Cert k X) :
    ∃ r : Cert k (X.tensor bundle), ∀ w, r.err w ≤ q.err w

private lemma receive (k : Kit l m) (A : R.N) (U : (R.ofN A).Cut)
    (hu : m.sample.Code (R.ofN A) U) :
    ∃ (X : m.H.Bundle) (f : Mor X.obj ((wc m).bundle A).obj),
      f.SatMono ∧ Nonempty (IsoA ((down m).bundle X).obj hu.rational.subbundle.obj) := by
  let p : m.D.sub.sys.pred A :=
    ⟨U,(k.optimizer.toAction.D_mem _).mpr hu.core⟩
  let Y := (wc m).bundle A
  let x : Y.Cut := (m.horiz false).cut p
  have e : (down m).cut x = U := k.horiz.realize_cut p
  have hx : Y.Rational x := by
    rw [← Bundle.d_ne_bot, ← (down m).d_cut k.horiz.cutExact x, e]
    exact Bundle.d_ne_bot.mpr hu.rational
  refine ⟨hx.subbundle, _, (Y.sat x).satMono_incl hx.isSat.2, ?_⟩
  let u := ((down m).exactC.map_monic (Y.sat x).incl_monic).seq ((down m).ciso A).hom_monic
  refine ⟨u.iso ((R.ofN A).sat U).incl_monic ?_⟩
  rw [Mor.range_seq,Sb.range_incl]
  change (down m).sub _ = _
  rw [(down m).sub_sat hx, e]
  rfl

lemma Cushion.exists_cushion [KernelAPI] [DeviationAPI] (k : Kit l m)
    {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    Nonempty (Cushion k b ε) := by
  let := k.ambient
  obtain ⟨A,U,hu,ha,lo,-,small⟩ := k.setup.good.slope_code hb hε
  let V := hu.core.neutral.inN
  obtain ⟨X,f,hf,⟨e⟩⟩ := receive k V U hu
  let D := (down m).bundle X
  refine ⟨⟨X,?_,?_,?_⟩⟩
  · have rank : D.rank = rk U := R.rank_iso (D.mapIso hu.rational.subbundle e)
    have hi : rk U ≤ 1 := ((len _).sb_le U).trans ha.le
    rw [rank,abs_of_nonneg (sub_nonneg.mpr hi)]
    exact lo
  · exact (D.dAbs_iso hu.rational.subbundle e _).trans_lt small
  · intro Y q
    obtain ⟨r,g⟩ := (q.companion V).trim (X := Y.tensor X) (hf.whiskerLeft _)
    refine ⟨r,fun w => ?_⟩
    rw [g]
    refine (q.companion_err V w).trans ?_
    change A.rank * _ ≤ _
    rw [ha, one_mul]

end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
