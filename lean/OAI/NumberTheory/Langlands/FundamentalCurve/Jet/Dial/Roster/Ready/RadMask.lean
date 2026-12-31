module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster.Ready.Meter
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.TapePrimes

/-!
# Dial transport
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections Arith
open scoped Ac

namespace Roster

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {ι : Type} [Fintype ι]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {r : Roster P L G ι} {B C : Box L}

namespace Ready

variable (h : r.Ready)
include h
variable [LengthComplete R.G] {E F : Set (TimeGroup G)}
variable {p : Nat.Primes} {u w : ℝ}

omit [LengthComplete R.G] in
lemma radial_iso (hp : p ∈ r.motion.retained) (le : u ≤ w) (B) :
    (r.radial B p u w).IsIso :=
  (r.radial_has B p u w).isIso fun i =>
    (h.phase i).tape.radSG_iso ((h.phase i).subset hp) _ (add_le_add_left le _)

lemma facet_stable (B f) : r.Stable B (fun w => r.facet B w f) where
  splits w := h.facet_splits B w _
  rad {p u w} hp le := by
    have eq : (r.radial B p u w).pull (r.facet B w f) = r.facet B u f := by
      rw [facet, facet, (r.radial_has B p u w).pull]
      exact congrArg _ (funext fun i => (h.phase i).label.slot_rad_pull (h.phase i).tape
        ((h.phase i).subset hp) _ (add_le_add_left le _) _)
    rw [← eq, (h.radial_iso hp le B).epic.push_pull]

lemma mask_stable (B) (e : MeasurableSet E) : r.Stable B (fun w => r.mask B w E) := by
  simp_rw [r.mask_eq _ _ e]
  exact h.facet_stable ..

lemma dial_eq {U} (x : r.Stable B U) (u w) :
    r.dial B u (U u) = r.dial B w (U w) := by
  wlog le : u ≤ w generalizing u w
  · exact (this w u (le_of_not_ge le)).symm
  obtain ⟨p,hp⟩ := (infinite_of_isSparse_compl h.valid.sparse).nonempty
  have k := (h.radial_iso hp le B).monic
  refine MeasureTheory.Measure.ext fun E e => ?_
  rw [h.reads (x.splits u) _ e, h.reads (x.splits w) _ e,
    ← x.rad hp le, ← (h.mask_stable B e).rad hp le, ← k.push_inf]
  exact congrArg _ ((len R.G).sb_push_monic k _).symm

end Ready

end Roster

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
