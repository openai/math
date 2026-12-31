module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Tied
public import OAI.NumberTheory.Langlands.WeightMonodromy.Polygon.Image
public import OAI.NumberTheory.Langlands.WeightMonodromy.Polygon.Potential

import OAI.NumberTheory.Langlands.Pure
import OAI.NumberTheory.Langlands.PolygonGrades
import OAI.NumberTheory.Langlands.FRep.SubquotAPI
import OAI.NumberTheory.Langlands.FRep.LocalBasic
import OAI.NumberTheory.Langlands.FinPlace.Residue

/-!
# Further results
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Polygon

open ArithmeticGeometry.Langlands Extensions
open Multiset WeilDegree

private lemma next {L H : Multiset ℝ} (he : L = H) {a : ℕ} (ha : a < L.card)
    (hb : L.HasBreak a) :
    ∃ b, Tied L H a b := by
  subst H
  let s := (Finset.range L.card).filter (fun j => L.orderStat a = L.orderStat j)
  have hm : a ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha,rfl⟩
  let j := s.max' ⟨a,hm⟩
  have hj : a ≤ j := Finset.le_max' _ _ hm
  have hj' : j ∈ s := s.max'_mem _
  obtain ⟨h,h'⟩ := Finset.mem_filter.mp hj'
  refine ⟨j+1,by omega,Finset.mem_range.mp h,hb,fun _ ht => ?_, h',
    Or.inr (fun _ _ _ => rfl)⟩
  refine lt_of_le_of_ne (orderStat_mono (by omega) ht) fun e => Nat.not_succ_le_self j
    (Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht,h'.trans e⟩))

variable [PeriodRings] [LocalWDData] [GeoAPI] [LocalWDTheory]
  [PeriodRingFacts] [GlobalWeightMonodromy] [LocalWDCrisAPI] [LocalWDExteriorAPI]
  [InvariantLift] [LocalAvatar] [LocalReciprocity] [GeoInertiaAPI] [UnramifiedComparison]
  {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {X : FRep (QpBar p) (AbsGal F)} {v : FinPlace F} {g : LocalWeil v.Comp}
  {i : QpBar p →+* ℂ}
  (hx : X.Geometric) (hg : deg g = 1) (hb : HodgeBounds X v g i)

include hx hg hb

private lemma tie {a b : ℕ} (t : Tied (X.wdExponents v g i) X.meanHT a b) :
    ∃ (ha : a ∈ X.contacts v g i) (hb : b ∈ X.contacts v g i),
      ∀ f : X.ContactFlag v g i,
        TiedPiece X v g i a b ((X.loc v).subquot (f.step ⟨a, ha⟩) (f.step ⟨b, hb⟩)) :=
  ties hx hg t hb (fun hp _ => potential hg (by rwa [v.resChar_comp]))

private lemma flag (he : X.wdExponents v g i = X.meanHT) :
    (X.loc v).Potentially fun Y => Y.HasFullFlag := by
  have hc := card_exp (g := g) i hx
  obtain ⟨f⟩ := hb.contact
  have aux (k : X.contacts v g i) : SmallFlags ((X.loc v).sub (f.step k)) := by
    induction h : X.dim - k using Nat.strong_induction_on generalizing k with
    | h n ih =>
      by_cases hk : k.1 < X.dim
      · obtain ⟨b,t⟩ := next he (hk.trans_eq hc.symm) k.2.2.1
        obtain ⟨_,hB,ht⟩ := tie hx hg hb t
        let B : X.contacts v g i := ⟨b,hB⟩
        have lt : k.1 < B.1 := t.lt
        have e := (X.loc v).ses_subquot (f.anti (show k ≤ B from lt.le))
        exact SmallFlags.glue e (ih (X.dim - B) (by omega) B rfl)
          (flags (((hx.loc v).sub _).of_subquotient e.isSubquotient_right)
            (ht f).mono (fun h => (ht f).pot (by rwa [v.resChar_comp] at h)))
      · exact .small (by rw [f.dim]; omega)
  let z : X.contacts v g i := ⟨0,by omega, fun h => absurd h (by omega), by rw [he]⟩
  have e := (X.loc v).ses_sub_quot (f.step z)
  have d := e.dim
  rw [f.dim,FRep.dim_loc] at d
  have : z.1 = 0 := rfl
  exact (SmallFlags.glue e (aux z) (.small (by omega))).potential

variable [GoodPrimeConsequences] [PNT.FrobeniusDensity]

private lemma further : HodgeFurther X v g i where
  rank_sizes := (X.wd v).rank_sizes
  rank_grades := (X.wd v).rank_grades
  nil h P := by
    have s := hb.slopes h P
    have hn := (X.wd v).nil_bound (s.mono.trans s.spread)
    rwa [show (X.fiberHT v P).card = X.dim from card_orderMean] at hn
  cubic hp := cubicBounds_of_grades hb.complex (exponents_pure i hg (pure hx hp))
  ties := tie hx hg hb
  flag := flag hx hg hb
  proj := projective_of_contact hx hg hb (image hx)

omit hx hg hb

public theorem hodgeMoreAPI [HodgeAPI] : HodgeMoreAPI where
  further h _ _ d _ := further h d (HodgeAPI.bounds h _ _ d _)
  image h := image h
  ufm := ufm

end OAI.NumberTheory.Langlands.WeightMonodromy.Polygon
