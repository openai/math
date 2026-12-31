module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Mill
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Rational.BundleID
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowAPI
import OAI.NumberTheory.Langlands.LWireBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.LiftAction
import OAI.NumberTheory.Langlands.FundamentalCurve.Stability
import OAI.NumberTheory.Langlands.StrictPoint
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Domain
import OAI.NumberTheory.Langlands.FundamentalCurve.Generic

/-!
Bridge to strict identifications with subbundle or quotient. Used for
interpreting denominators (`fc:binary:denominator`).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  (L : T.Level) {X Y : B.R.NG}

def IdentifiesSub (K : (B.R.ofNG Y).Cut) (i : Mor X Y) : Prop :=
  ∃ (U : (L.wire Y).Cut) (h : (L.wire Y).Rational U),
    L.liftCut U = K ∧ ∃ e, (L.wire X).StrictIso h.subbundle e ∧
      L.liftArrow (e.hom ≫ₐ U.incl) = i

def IdentifiesQuot (K : (B.R.ofNG X).Cut) (p : Mor X Y) : Prop :=
  ∃ (U : (L.wire X).Cut) (h : (L.wire X).Rational U),
    L.liftCut U = K ∧ ∃ e, h.quotBundle.StrictIso (L.wire Y) e ∧
      L.liftArrow (U.proj ≫ₐ e.hom) = p

variable [SecondCountableTopology T.K]



private theorem size_rank (X : B.R.NG) : L.wires.size X = (L.wire X).rank := by
  rw [Wires.size, ← L.liftArrow_aid X]
  exact (L.liftArrow_rank _).trans ((len _).rk_aid _)

variable [L.CoreScores]

theorem steady_liftArrow_iff (r : ℝ) (f : Mor (L.wire X).gen (L.wire Y).gen) :
    L.wires.score.Steady r (L.liftArrow f) ↔
    (L.wire X).Strict (L.wire Y) f ∧
      ∀ x : Point L.H, (L.wire X).obsRank (L.wire Y) x f = r := by
  have n : L.wires.score.rank (L.liftArrow f) = (len _).rk f :=
    L.liftArrow_rank _
  constructor
  · intro h
    have s := (L.strict_liftArrow _).mp h.strict
    refine ⟨s, fun x => ?_⟩
    by_cases g : x = .generic _
    · rw [g, Point.obsRank_generic s.rat, ← n, h.rank]
    · exact (L.q0_liftArrow s.rat ⟨x, Point.isGeneric_iff.not.mpr g⟩).symm.trans (h.q ..)
  · rintro ⟨s, a⟩
    have h := (L.strict_liftArrow _).mpr s
    exact ⟨h, n.trans ((Point.obsRank_generic s.rat).symm.trans (a _)), fun x =>
      (L.wires.score.rank_tan (h.strictAt x)).trans ((L.q0_liftArrow s.rat x).trans (a _))⟩

theorem identifiesSub_iff (K) (i : Mor X Y) :
    L.IdentifiesSub K i ↔ L.wires.FirmIn i ∧ (B.R.ng.map i).range = K := by
  rw [Wires.FirmIn, size_rank]
  constructor
  · rintro ⟨U, h, rfl, e, he, rfl⟩
    obtain ⟨s, r, a⟩ := (h.iso_subbundle_iff _).mp ⟨e, he, rfl⟩
    rw [steady_liftArrow_iff, ← L.liftCut_range, r]
    exact ⟨⟨s, a⟩, rfl⟩
  · rintro ⟨hi, r⟩
    obtain ⟨f, hf, rfl⟩ := hi.strict.rat
    obtain ⟨s, a⟩ := (L.steady_liftArrow_iff ..).mp hi
    have hr : (L.wire Y).Rational f.range := ⟨_, hf.fiber_im⟩
    obtain ⟨e, he, w⟩ := (hr.iso_subbundle_iff _).mpr ⟨s, rfl, a⟩
    exact ⟨_, hr, (L.liftCut_range _).trans r, e, he, congrArg _ w⟩

theorem identifiesQuot_iff (K) (p : Mor X Y) :
    L.IdentifiesQuot K p ↔ L.wires.FirmOut p ∧ (B.R.ng.map p).ker = K := by
  rw [Wires.FirmOut, size_rank]
  constructor
  · rintro ⟨U, h, rfl, e, he, rfl⟩
    obtain ⟨s, r, a⟩ := (h.iso_quotBundle_iff _).mp ⟨e, he, rfl⟩
    rw [steady_liftArrow_iff, ← L.liftCut_ker, r]
    exact ⟨⟨s, a⟩, rfl⟩
  · rintro ⟨hp, r⟩
    obtain ⟨f, hf, rfl⟩ := hp.strict.rat
    obtain ⟨s, a⟩ := (L.steady_liftArrow_iff ..).mp hp
    obtain ⟨e, he, w⟩ := (hf.ker.iso_quotBundle_iff _).mpr ⟨s, rfl, a⟩
    exact ⟨_, hf.ker, (L.liftCut_ker _).trans r, e, he, congrArg _ w⟩

theorem provides_iff {q : LieQuotient T.K} (m : Mill q) (A C : Profile q.G)
    (i : Mor X m.wire) (p : Mor m.wire Y) :
    m.Provides L A C i p ↔
    lie q ≤ L ∧ C.mass ≤ m.w ∧ A.mass ≤ m.w ∧
      L.IdentifiesSub (m.kernel C) i ∧ L.IdentifiesQuot (m.kernel A) p := by
  rw [identifiesSub_iff, identifiesQuot_iff]
  exact ⟨fun ⟨a, ⟨b, c, d⟩, e, f, g⟩ => ⟨a, b, e, ⟨c, d⟩, f, g⟩,
    fun ⟨a, b, e, ⟨c, d⟩, f, g⟩ => ⟨a, ⟨b, c, d⟩, e, f, g⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
