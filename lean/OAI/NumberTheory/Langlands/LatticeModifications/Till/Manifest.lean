module

public import OAI.NumberTheory.Langlands.LatticeModifications.Till.Salary

import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.BookEuler
import OAI.NumberTheory.Langlands.BookUtil
import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Util
import Mathlib.Algebra.MvPolynomial.Funext

/-! # Polynomial semantics of salary -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Till

open CategoryTheory _root_.Filter Topology Collapse Lab MvPolynomial
open scoped NNRat
open Euler
open scoped CoeffNorm

variable {σ : Type} {L : Lab σ} {d : Direction L} {I : Type}
    {U : UFrame I} {T : I → Till d} {dim : ℕ}
    [BookLaw]

namespace League

variable (v : League U T dim)
include v

lemma euler_limit (a : (hall U T).bup.pre.Obj)
    {X : (merger U T).C.Obj} (e : (hall U T).bup.ob a ≅ X) :
    Tendsto (fun i => (T i).home.P.χ (a.1 i)) U.f (𝓝 ((merger U T).P.χ X)) := by
  have w := v.crew.stock.inPrint
  erw [← w.bench.χ_iso e]
  refine (w.χ a).congr fun i => ?_
  change ((1 : ℝ) : ℂ) • (Route.id _).pull _ = _
  rw [Complex.ofReal_one,one_smul]
  refine MvPolynomial.funext fun z => ?_
  erw [← neg_neg z,Route.eval_pull]
  rfl

lemma fare_limit {z} (hz : z ∈ d.cone.ctube) (a : (hall U T).bup.pre.Obj)
    {X : (merger U T).C.Obj} (e : (hall U T).bup.ob a ≅ X) :
    Tendsto (fun i => (T i).home.P.fare z (a.1 i)) U.f (𝓝 ((merger U T).P.fare z X)) := by
  rw [← (merger U T).P.fare_iso z e]
  exact (v.crew.stock.inPrint.fare hz a).congr fun _ => Catalog.bid_family U (grounds T) z _ _

end League

namespace Fleet

open Langlands

variable [Module ℚ≥0 d.desk.E] [TillLaw] [Price.InitialAPI] [RateTheorem]
    (v : Fleet U T dim) {s t w : d.desk.Script}
include v

lemma salary_blend (hs : d.Eligible s) (ht : d.Eligible t) (hw : d.Eligible w)
    {z} (j : d.desk.Blend s t z w) (X) :
    salary U T s X = salary U T t X + z • salary U T w X := by
  obtain ⟨a,⟨e⟩⟩ := v.league.crew.stock.inPrint.valid.exists_rep X
  refine tendsto_nhds_unique (v.salary_limit hs a e) (((v.salary_limit ht a e).add
    ((v.salary_limit hw a e).const_smul z)).congr' ?_)
  filter_upwards [v.league.valid] with i b
  exact (b.register.laws.blend hs.sound ht.sound hw.sound (b.register.reads hs.sound)
    (b.register.reads ht.sound) (b.register.reads hw.sound) j _ (b.top _)).symm

lemma salary_defect (hs : d.Eligible s) (ht : d.Eligible t)
    {A} (j : d.desk.Blend s t 1 (d.desk.whole A)) (X) :
    salary U T s X = salary U T t X + Euler.diff A ((merger U T).P.χ X) := by
  obtain ⟨a,⟨e⟩⟩ := v.league.crew.stock.inPrint.valid.exists_rep X
  have g : Tendsto (fun i => Euler.diff A ((T i).home.P.χ (a.1 i))) U.f
      (𝓝 (Euler.diff A ((merger U T).P.χ X))) :=
    tendsto_linear_degree (A := Euler.diff A) (L := fun _ => Euler.diff A)
      (v.league.valid.mono fun i b => b.bench.degree (a.1 i))
      (v.league.euler_limit a e) (fun _ => tendsto_const_nhds)
  refine tendsto_nhds_unique (v.salary_limit hs a e) (((v.salary_limit ht a e).add g).congr' ?_)
  filter_upwards [v.league.valid] with i b
  erw [b.register.laws.blend hs.sound ht.sound (d.desk.sound_whole _)
    (b.register.reads hs.sound) (b.register.reads ht.sound) (b.register.laws.whole _) j _
    (b.top _),one_smul]
  rfl

theorem salary_value_le
    {x z : d.desk.ι → ℂ} {m} (hz : z ∈ d.cone.ctube) (hm : 0 ≤ m)
    (hx : d.cone.FitsC (x + z) (m • im z))
    (hs : d.Eligible s) {tag r} (hc : d.Cheap s tag r (im z))
    (l : List (d.desk.ι → ℝ)) (hl : ∀ y ∈ l, d.cone.Fits (r • y) (im z))
    (X) :
    ‖runeAt x l (salary U T s X)‖ ≤
      rate dim (tag.j+l.length) tag.c tag.dep m / r ^ (tag.j+l.length) *
        ((merger U T).P.fare z X).m := by
  obtain ⟨a,⟨e⟩⟩ := v.league.crew.stock.inPrint.valid.exists_rep X
  exact le_of_tendsto_of_tendsto (tendsto_linear_degree
      (A := runeAt x l) (L := fun _ => runeAt x l) (v.wage_degree hs a)
      (v.salary_limit hs a e) (fun _ => tendsto_const_nhds)).norm
    ((v.league.fare_limit hz a e).fare_m.const_mul _)
    (v.equipped.mono fun _ b => b.value_le hz hm hx hc l hl _)

end Fleet
end OAI.NumberTheory.Langlands.LatticeModifications.Till
