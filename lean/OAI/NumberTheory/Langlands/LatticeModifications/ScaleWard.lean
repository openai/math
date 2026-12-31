module

public import OAI.NumberTheory.Langlands.LatticeModifications.Till.Manifest
public import OAI.NumberTheory.Langlands.LatticeModifications.Till.LeagueWard
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Paper

import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.WardShift
import OAI.NumberTheory.Langlands.BookUtil

/-! # Invertible scalar -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Till

open _root_.CategoryTheory _root_.Filter _root_.Topology Collapse Lab MvPolynomial
open scoped NNRat
open Euler
open scoped CoeffNorm

variable {σ : Type} {L : Lab σ} {d : Direction L} {I : Type}
    {U : UFrame I} {T : I → Till d} {dim : ℕ}
    [BookLaw] [Price.InitialAPI]

/-- As in `League.ward_eq`. -/
lemma League.ward_zero (v : League U T dim)
    {m} (p : Lift U T d.desk.top m) {X} (w : m.Ward X)
    (e) :
    Euler.diff (d.desk.deriv (d.desk.v e)) ((merger U T).P.χ X) = 0 := by
  classical
  let a := Function.update (arrow U T) d.desk.top m
  have f (e) : Lift U T e (a e) := by
    by_cases l : e = d.desk.top
    · simpa [a,l]
    · simpa [a,l] using v.lift e
  have b := v.crew.stock.inPrint
  have r : Mark.Adds a := by
    refine Mark.Trace.adds ?_ b.valid f (v.valid.mono fun _ q => q.law.add)
    let := b.valid.pre_stable
    exact ⟨this,(hall U T).bup.q.exact,fun x j => b.valid.verdier.isZero_iff.mpr (b.thin x j)⟩
  exact r.diff_zero (d.desk.dom_top e) (by simpa [a]) b.bench (v.moves (f e))

end OAI.NumberTheory.Langlands.LatticeModifications.Till

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
open Till Lab Collapse _root_.Filter
open scoped NNRat

variable {R : Roster} {S : Shape R} {A : Ordnance S} {σ : Type} [Finite σ]
    {q : Counter S σ}

variable [Module ℚ≥0 q.dir.desk.E] {I : Type} {U : UFrame I} {T : I → Till q.dir} {dim : ℕ}
    [BookLaw] [Price.InitialAPI] [TillLaw] [RateTheorem]

def scroll (v : Fleet U T dim) (X : (merger U T).C.Obj) : Paper q where
  χ := (merger U T).P.χ X
  read s := salary U T s X
  blend i j k z := v.salary_blend i j k z _
  diff i j e := v.salary_defect i j e _

lemma cap_scroll (v : Fleet U T dim) (X)
    {z x l r m a} (p : PriceBox q z x l r m a) (tag) :
    ((scroll v X).meter (runeAt x l)).Cap tag r
      (rateCap tag l.length dim r m a * ((merger U T).P.fare z X).m) := by
  intro _ hc
  exact v.salary_value_le p.ok p.aspect p.point (hc.eligible (orthant_nn.mpr fun _ => zero_le_one))
    ((hc.smul p.unit).mono p.lower) l p.asks X

theorem scroll_no_loss (v : Fleet U T dim)
    {m} (p : Lift U T q.desk.top m) {X} (w : m.Ward X)
    {F} {j : Interval} (h : F ∈ j.loss q)
    (L) : F ((scroll v X).meter L) = 0 :=
  ((scroll v X).plays L).no_loss h (v.league.ward_zero p w)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
