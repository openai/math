module

public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.Cell
public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.LowBox.MaskAtom
public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.PointTest
public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.Sharp
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SpecializationAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationPhase
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ActualAlignment
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermSparse

/-!
# Leaf estimates for the cell bridge
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.Cell

open Combinatorics.Langlands

open ArithmeticIntersections Arith TimeGroup
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {A : R.Bundle}

open Filter

variable [Ambient R] {l : t.Label G} {m : PrimeMotion P G} {γ : ReturnGerm P}
variable {e : LowBox L} {z : TimeGroup G} {U} {c} (C : Cell m γ e z U c)
variable (ph : l.PrePhase m) (jet : Jet.SpecializationLaws l m.sample)
variable (vt : (t.amplify A).Valid) (w : ℝ)

include ph

theorem base_cost [EvalRank] (x : Probe A) :
    ∀ᶠ i in γ.filter, e.Cost t w i (C.edge l w i) (C.base l w A) x 0 := by
  filter_upwards [γ.avoid_sparse ph.motion.sparse] with i hi
  have hi : i.2.1 ∈ m.retained := not_not.mp hi
  have v : l.ValidAt i.2.1 (m.h i.2.1) :=
    ⟨ph.tape,ph.label,ph.subset hi,ph.localAt hi⟩
  have := ph.tape.places.spec v.mem
  apply e.mask_cost
  apply v.slot_aligned i.2.2 (e.cross i.2.1)
  rw [zpow_neg, zpow_one]
  exact C.align i

variable [EvalRank] [SpCylAPI] {ε : ℝ}
include jet vt

omit [Ambient R] in
theorem leaf_cost (hε : 0 < ε) (x : Input A G) (ok : x.OK m.sample)
    (sh : Sharp l m.sample U c ε x) :
    ∀ᶠ i in γ.filter,
      e.Cost t w i (C.edge l w i) (e.basic l m.sample w z x)
        (e.test m.sample γ z x) (t.mult * C.mass * (e.d * ε)) := by
  filter_upwards [γ.avoid_sparse ph.tape.sparse,C.thin] with i hi thin
  have hp : i.2.1 ∈ t.uses := not_not.mp hi
  have := ph.tape.places.spec hp
  have nn := mul_nonneg (mul_nonneg ph.tape.mult_pos.le C.mass_nn) (mul_nonneg e.nonneg hε.le)
  cases x with
  | fixed => exact e.fixed t w i _ _ nn
  | step g => exact e.step t w i vt hp _ (g z - e.h) nn
  | jet Y =>
    refine e.active t w i _ _ (Jet.slotJet l m.sample (e.C i.2.1) w A Y)
      (fun n => m.sample.act A (target m γ z n) Y) _ _ ?_ ?_
    · exact e.thru_le t w i (jet.slot_cross w hp (e.cross i.2.1) ok).le
    · rw [← C.low_mass i]
      exact sh (C.low_fit i) thin

variable [IsDense R] [GermExactAPI] [HighAPI] {w}
variable {p : Jet.Port L} {g : Profile G} {ι : Type} {x : ι → Input A G}

/-- Cell comparison, from the local colength to a generic fee on any port. -/
theorem bound (fit : p.Fits w g)
    (ok : ∀ j, (x j).OK m.sample) (cf : C.Fits p g x)
    (hε : 0 < ε) (sh : ∀ j, Sharp l m.sample U c ε (x j)) (r : LatExpr ι) :
    t.mult * C.mass * (e.localTest m.sample γ z r x - r.cost (fun _ => e.d * ε)) ≤
      e.h * e.B.band.upper * fee l m.sample p w g r x := by
  have hg : γ.Good := ⟨_,ph.tape.places,
    (γ.avoid_sparse ph.tape.sparse).mono fun _ h => not_not.mp h⟩
  have hk : ∀ᶠ i in γ.filter, (e.lo t w i).rank - rk (C.edge l w i) = t.mult * C.mass := by
    apply Eventually.of_forall
    intro i
    let q := Jet.Port.slot (e.C i.2.1)
    change (q.S t w).rank - rk (q.F l w (C.low i)) = _
    rw [jet.packet.rank (show q.Fits w (C.low i) from C.low_fit i),
      sub_sub_cancel, C.low_mass]
  apply le_trans (e.bridge t w γ hg vt (C.edge l w) _ hk r
    (fun j => e.basic l m.sample w z (x j)) (C.base l w A)
    _ _ (C.base_cost ph w)
    (fun j => C.leaf_cost ph jet vt w hε _ (ok j) (sh j)))

  apply mul_le_mul_of_nonneg_left _ (mul_nonneg e.pos.le e.B.band.upper_pos.le)
  have hf : (Jet.Port.slot e.B).Fits w C.high := C.high_fit
  have gen := jet.toGenericLaws
  apply le_trans _ (gap_anti_right (Feature.eval_anti gen fit cf.high r ok) _)
  apply le_trans _ (Feature.fee_res gen (fit.mono cf.high) cf.box hf r ok)
  apply gap_anti_right
  exact r.eval_mono fun j => e.le_basic_sup l m.sample w ph.tape ph.label gen z hf _ (ok j) (cf.near j)

end OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.Cell
