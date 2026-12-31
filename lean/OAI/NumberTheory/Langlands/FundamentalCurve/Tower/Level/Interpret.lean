module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Benchmarks
public import OAI.NumberTheory.Langlands.StrictPoint
import OAI.NumberTheory.Langlands.FundamentalCurve.WireBasic
import OAI.NumberTheory.Langlands.LWireBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
Interpret tangent comparisons on binary operators via bundle
specialization. For `fc:binary:eligible` and `fc:binary:selection` (1).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  (L : T.Level) {X Y : B.R.NG}
  [SecondCountableTopology T.K]

private theorem size_rank (X : B.R.NG) : L.wires.size X = (L.wire X).rank := by
  rw [Wires.size, ← L.liftArrow_aid X]
  exact (L.liftArrow_rank _).trans ((len _).rk_aid _)

variable [L.CoreScores]

private theorem iso (f : Mor X Y) :
    (∃ e : IsoA X Y, e.hom = f) ↔
    L.wires.score.rank f = (L.wire X).rank ∧ L.wires.score.rank f = (L.wire Y).rank := by
  rw [← size_rank, ← size_rank]
  constructor
  · rintro ⟨e, rfl⟩
    rw [L.wires.rank_iso, L.wires.size_iso e]
    exact ⟨rfl, rfl⟩
  · exact fun p => L.wires.rank_full p.1 p.2

variable {f g : Mor (L.wire X).gen (L.wire Y).gen}

theorem iso_liftArrow :
    (∃ e : IsoA X Y, e.hom = L.liftArrow f) ↔ f.IsIso := by
  rw [L.iso, (len_faithful _).isIso_iff]
  rw [show L.wires.score.rank _ = _ from L.liftArrow_rank f]
  rfl


theorem iso_tan_liftArrow (x : L.Pt) (p : PointFunctor L.H) (hp : p.point = x.toPoint)
    (hf : (L.wire X).Strict (L.wire Y) f) :
    (∃ e : IsoA X Y, e.hom = L.wires.score.tan x (L.liftArrow f)) ↔
    (p.specArrow (L.wire X) (L.wire Y) f).IsIso := by
  rw [L.iso, Mor.isIso_iff, p.specMono (hf.strictAt _), p.specEpic (hf.strictAt _), hp,
    L.wires.score.rank_tan (((L.strict_liftArrow _).mpr hf).strictAt x), L.q0_liftArrow hf.rat]

theorem tan_eq_liftArrow (x : L.Pt) (p : PointFunctor L.H) (hp : p.point = x.toPoint)
    (hf : (L.wire X).Strict (L.wire Y) f) (hg : (L.wire X).Strict (L.wire Y) g) :
    L.wires.score.tan x (L.liftArrow f) = L.wires.score.tan x (L.liftArrow g) ↔
    p.specArrow (L.wire X) (L.wire Y) f = p.specArrow (L.wire X) (L.wire Y) g := by
  have tf := ((L.strict_liftArrow _).mpr hf).strictAt x
  have tg := ((L.strict_liftArrow _).mpr hg).strictAt x
  have r : (L.wire X).Strict (L.wire Y) (f-g) := sub_eq_add_neg f g ▸ hf.add hg.neg
  have h := p.specAdd (r.strictAt _) (hg.strictAt _)
  rw [sub_add_cancel] at h
  rw [← sub_eq_zero, ← L.wires.score.tan_sub tf tg,
    ← L.wires.score.rank_eq_zero, L.wires.score.rank_tan (tf.sub tg), ← L.liftArrow_sub,
    L.q0_liftArrow r.rat, ← hp, ← p.specRank (r.strictAt _), h,
    add_eq_right, (len_faithful _).rk_eq_zero]


theorem totalIso_liftArrow (hf : (L.wire X).Strict (L.wire Y) f) :
    @Wires.TotalIso _ _ _ _ L.wires _ _ (L.liftArrow f) ↔
    f.IsIso ∧ ∀ x : L.Pt, (x.toPoint.rep.specArrow (L.wire X) (L.wire Y) f).IsIso :=
  and_congr L.iso_liftArrow (forall_congr' fun x => L.iso_tan_liftArrow x _ x.toPoint.rep_point hf)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
