module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RunnerMorph
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalMPAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSeq
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionReturn
public import Mathlib.SetTheory.Cardinal.Continuum
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReturnFilter.ReturnPlace
import OAI.NumberTheory.Langlands.SeqUnit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SeqEval

/-! # Returning to a phase -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith ED
open Cardinal Filter

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
variable {S : Arith} {f : Map R S} {θ : Cardinal}

/-- Even without a phase chosen upstairs, the composite with a return
eventually respects the phase downstairs. -/
theorem RunnerMorph.back_self [EvalMPAPI] (h : l.UnitPhase m) (hs : s.Valid)
    (str : f.Strong) (large : 𝔠 < θ) (ret : ReturnFilter f θ) :
    ∀ᶠ r in ret.l, RunnerMorph (f.seq r.toMap) l m s l m s := by
  have small (α : Type) [Countable α] : #α < θ :=
    mk_le_aleph0.trans_lt (aleph0_lt_continuum.trans large)
  have place : ∀ᶠ r in ret.l, ∀ a,
      r.place (f.place (P.place a)) = P.place a :=
    (eventually_cardinal_forall (small _)).mpr fun _ => ret.place_eq rfl large
  have motion : ∀ᶠ r in ret.l, ∀ a : m.retained, ∀ e,
      m.h a (f.eval _ (f.place (P.place a)) (r.eval _ _ e)) = m.h a e :=
    (eventually_cardinal_forall (small _)).mpr fun a =>
      ret.back_eval large rfl (h.motion.continuous a.2)
  have scalar : ∀ᶠ r in ret.l, ∀ a,
      r.cT.mapUnit (f.cT.mapUnit (s a)) = s a :=
    (eventually_cardinal_forall (small _)).mpr fun a =>
      ret.back_c_mapUnit (s a)
  filter_upwards [place, motion, scalar] with r hp hm hc
  refine ⟨⟨h, h, str.seq r.strong, fun a => f.seq_place_eq _ rfl (hp a),
    rfl, rfl, ?_⟩, hs, hs, fun a => (f.seq_c_mapUnit ..).trans (hc a)⟩
  intro a ha e
  rw [f.seq_eval _ rfl (hp a)]
  exact hm ⟨a,ha⟩ e

end OAI.NumberTheory.Langlands.FundamentalCurve
