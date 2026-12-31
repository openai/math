module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Sites
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Warehouse.Finish
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ideal.IdealPlace
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Twin
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Splits
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Joins
import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Compare

/-! Realization independence. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

open Watch

variable {D : Venue L} {S : Arith} {j : Map L.H S}
   [LinesInvertible S] [Grid L]

lemma Ideals.place (b : D.Ideals j) {V} (c : Cell V) :
    ∃ v : S.Place, v.weight = (eta L).real V ∧
      ∀ s, 0 ≤ s → v.lock s = D.ideal j (flag V s) := by
  have cone := fun {s} => @flag_cone _ _ _ _ V c.measurable c.finite s
  have z : flag V 0 = 0 := by ext x; by_cases hx : x ∈ V <;> simp [flag,hx]
  obtain ⟨v,w,h⟩ := Ideal.place (fun s => D.ideal j (flag V s))
    c.real_pos (by rw [z,b.zero])
    (fun s hs => by
      rw [b.mass (cone hs),flag,integral_indicator c.measurable,
        setIntegral_const,smul_eq_mul,mul_comm])
    (fun s t hs ht => by
      rw [← b.add (cone hs) (cone ht)]
      congr 1
      ext x
      by_cases hx : x ∈ V <;> simp [flag,hx])
  exact ⟨v,w, fun s hs => Ideal.form_injective
    ((v.form_lock hs).trans (h s hs))⟩

variable [SlopeTensor B.R] [SlopeTensor S] [EvalPointKit S] [HavePointCore]

lemma Laws.visit_at (a : L.D.Structured)
    (d : D.Laws) (b : D.Ideals j) {V} (c : Cell V) :
    ∃ v r, D.Visit j V v r := by
  obtain ⟨v,w,h⟩ := b.place c
  have t : Twin (baseMap L) j (D.spot V) v := by
    refine ⟨w.trans (d.real_weight c), ?_⟩
    intro M s hs
    obtain ⟨cone,p⟩ := d.ideals.shift (d.visit c) hs
    have k : (D.spot V).lock s = D.ideal (baseMap L) (flag V s) :=
      Ideal.form_injective (((D.spot V).form_lock hs).trans p.symm)
    rw [k,h s hs]
    exact (b.integral cone M).2.trans (d.ideals.integral cone M).2.symm
  exact ⟨v,Twin.visit a t (d.visit c) (d.area c)⟩

variable [TotalOnKit S] [Gauge.CompleteReplica S]
    [RankQuotients.{0}] [ChamberGrade] [EvalRank]
    [∀ v : B.R.Place, v.canSpec.Good] [∀ v : S.Place, v.canSpec.Good]
    [RangeAPI] [L.H.IsDense] [ResolutionAPI false]

theorem Laws.site (a : L.D.Structured)
    (d : D.Laws) (i : Map L.H S) : D.Site i := by
  have b := (d.toCorrespondence.warehouse (ι := i) d.toBills).ideals
  refine ⟨b, fun I => ?_, d.visit_at a b, ?_, ?_⟩
  · have fin : edist I 1 < ∞ := by
      rw [Ideal.edist_of_le I.le_unit]
      exact ENNReal.ofReal_lt_top
    obtain ⟨K,_,k⟩ := LinesInvertible.inverse I.form fin
    exact ⟨K,k⟩
  · intro _ _ r h _ _ _ _ e s G t y age
    simpa using (d.pins.eval_trial i.toTMap i.rank_eq zero_lt_one (x := r e) e
      (fun _ _ => by rw [h.read, one_mul,one_mul]) s G t y age).symm
  · intro _ _ r h _ _ _ e s t y age
    rw [wire_eq_trial]
    simpa using (d.pins.eval_trial i.toTMap i.rank_eq zero_lt_one (x := r e) e
      (fun _ _ => by rw [h.read,one_mul,one_mul]) s (L.horiz false).F.toAF t
        (fun k => (L.horiz false).cut (y k)) age).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
