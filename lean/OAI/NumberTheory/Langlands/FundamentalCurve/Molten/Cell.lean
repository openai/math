module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Cosets
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PlacesGap

/-! Lengths of specialized cells. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Molten

open MeasureTheory.Langlands

open ArithmeticIntersections Arith _root_.MeasureTheory Set Filter
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {p : Nat.Primes}
variable (ht : t.Valid) (hl : l.Valid) (hp : p ∈ t.uses) (e : P.Eval p)

include ht hl hp

theorem counts [EvalRank] : Counts l e := by
  have := ht.places.spec hp
  constructor
  · intro B w a b s hs
    have size (r) (hr : MeasurableSet r) :
        e.len (l.spCell p B w a b r).obj =
          width a b * ((t.S B w).rank * (haarProb G).real r) := by
      unfold Tape.Label.spCell PrimePlaces.sp
      rw [e.len_sp, hl.rank B w hr]
    have top : l.spCell p B w a b univ = ⊤ := by
      rw [Tape.Label.spCell, hl.cell_univ, ht.places.sp_top hp]
    have hl' := size univ MeasurableSet.univ
    rw [top, ← e.subrank_apply ((P.place p).isLocal_reduce ..), e.subrank_top,
      probReal_univ, mul_one] at hl'
    rw [size s hs, hl']
    ring
  · intro B w a b s r hs hr h
    apply ht.places.sp_mono hp
    have hi : (s ∩ r : Set G) =ᵐ[haarProb G] s := by
      filter_upwards [h] with x hx using propext ⟨fun h => h.1, fun h => ⟨h, hx h⟩⟩
    have eq : l.cell B w (s ∩ r) = l.cell B w s := by
      apply eq_of_le_of_rk_ge (hl.cell_mono B w (hs.inter hr) hs inter_subset_left)
      rw [hl.cell_rank B w (hs.inter hr), hl.cell_rank B w hs, measureReal_congr hi]
    exact eq.ge.trans (hl.cell_mono B w (hs.inter hr) hr inter_subset_right)

omit ht hl hp
variable {e}

private theorem fill {v : R.Place} (E : v.Eval) {A B : R.C}
    (hA : v.IsLocal A) (hB : v.IsLocal B) {f : Mor A B} (hf : f.Epic)
    {S S' : Sb A} {T T' : Sb B}
    (src : E.len S.obj + E.len S'.obj = E.len A)
    (disj : E.len (S ⊓ S').obj = 0)
    (tgt : E.len T.obj + E.len T'.obj = E.len B)
    (h : E.gap (f.push S) T = 0) (h' : E.gap (f.push S') T' = 0) :
    E.dx (f.push S) T = 0 := by
  have zero : E.gap ⊤ (S ⊔ S') = 0 := by
    have ha := (E.subrank hA).mod S S'
    simp only [Place.Eval.subrank_apply, disj, src, add_zero] at ha
    rw [Place.Eval.gap, top_inf_eq, ha, ← E.subrank_apply hA, E.subrank_top, sub_self]
  have low := E.gap_push hA hB f ⊤ (S ⊔ S')
  rw [zero, Mor.push_top, hf.range, Mor.push_sup, Place.Eval.gap, top_inf_eq,
    ← E.subrank_apply hB, E.subrank_top, ← tgt] at low
  let r := E.subrank hB
  change r T + r T' - r (f.push S ⊔ f.push S') ≤ 0 at low
  change r.gap .. = 0 at h h'
  change r.dist .. = 0
  refine le_antisymm ?_ (r.dist_nonneg ..)
  have pos : 0 ≤ r (f.push S ⊓ f.push S') := E.len_nonneg _
  rw [Subrank.dist]
  linarith only [low, pos, h, h', r.mod (f.push S) (f.push S'), r.sub_le_gap (f.push S') T',
    r.sub_eq_gap_sub (f.push S) T]

theorem Counts.total (h : Counts l e) (B w a b) {s} (hs : MeasurableSet s) :
    e.len (l.spCell p B w a b s).obj + e.len (l.spCell p B w a b sᶜ).obj =
      e.len (P.reduce p a b (t.S B w).obj) := by
  rw [h.length _ _ _ _ hs, h.length _ _ _ _ hs.compl, measureReal_compl hs, probReal_univ]
  ring

theorem Counts.onto (h : Counts l e) {B C w a b s r}
    {f : Mor (P.reduce p a b (t.S B w).obj) (P.reduce p a b (t.S C w).obj)}
    (hf : f.Epic)
    (hs : MeasurableSet s) (hr : MeasurableSet r) (disj : Split l e B w a b s)
    (hin : e.gap (f.push (l.spCell p B w a b s)) (l.spCell p C w a b r) = 0)
    (hout : e.gap (f.push (l.spCell p B w a b sᶜ)) (l.spCell p C w a b rᶜ) = 0) :
    e.dx (f.push (l.spCell p B w a b s)) (l.spCell p C w a b r) = 0 :=
  fill e ((P.place p).isLocal_reduce ..) ((P.place p).isLocal_reduce ..) hf
    (h.total _ _ _ _ hs) disj (h.total _ _ _ _ hr) hin hout

end OAI.NumberTheory.Langlands.FundamentalCurve.Molten
