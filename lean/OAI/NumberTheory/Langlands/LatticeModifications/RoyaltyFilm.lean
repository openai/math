module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook.Booth
public import OAI.NumberTheory.Langlands.LatticeModifications.Till.Salary
public import OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Bundle.Collect

/-!
# Recovery includes horizontal wages

The limit of bare readings (full horizontal polynomial answer) is
the horizontal restriction of the reading on the recovered object.

`film_limit`: any eligible script, any bare input X and any
representative family u of f(X) (as in family category),
for intact b with revival (f, l) and a fleet.
Proof: both horizontal polynomials (on u_i in each row,
and on l(X) in merger) are read from payrolls of glossed
scripts, i.e. taking extra derivatives and reading at 0.
This leads to a coefficient limit by `Revival.payroll`.
Taking advantage of degree control (dimension bound D),
we use spool for both polynomials and needn't prove extra
properties, e.g. uniqueness.

See also `issue_limit` for the origin-only statement (doesn't
specify the horizontal polynomials, no fleet needed).
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory _root_.Filter Topology Euler Lab Film Collapse
open scoped CoeffNorm

variable [BookLaw] [Price.InitialAPI]
variable {I σ : Type} {U : UFrame I} {D : ℕ}

namespace Till

open scoped NNRat
variable [TillLaw] [RateTheorem] [Finite σ]
variable {L : Lab σ} {d : Direction L} {T : I → Till d} [Module ℚ≥0 d.desk.E]

set_option backward.isDefEq.respectTransparency.types false in
lemma Fleet.watch_salary (v : Fleet U T D) {s} (h : d.Eligible s)
    (X : (merger U T).C.Obj) :
    watch d.old (salary U T s X) =
    spool D (fun k => payroll U T (d.scaleGloss k s) X) := by
  obtain ⟨x,⟨e⟩⟩ := v.league.crew.stock.inPrint.valid.exists_rep X
  let p := fun i => watch d.old ((T i).register.read s (x.1 i))
  have lhs : Tendsto p U.f (𝓝 (watch d.old (salary U T s X))) :=
    tendsto_linear_degree (A := watch d.old) (L := fun _ => watch d.old)
      (v.wage_degree h x) (v.salary_limit h x e) (fun _ => tendsto_const_nhds)
  apply tendsto_nhds_unique lhs
  refine tendsto_spool ((v.wage_degree h x).mono (fun _ a => (watch_degree ..).trans a)) ?_
  intro k
  have g : d.Eligible (d.scaleGloss k s) := h.scaleGloss v.league.direction k
  rw [← (v.league.through g).isCharge.iso e]
  refine (v.league.tendsto g x).congr' (v.league.valid.mono fun i hi => ?_)
  simp only [p, wages, Direction.scaleGloss, Register.pay, hi.register.scaleGloss h.sound,
    runeAt_watch, map_zero]
  rw [runeAt_apply]

end Till

namespace Recovery.Bundle
open Wall Catalog Venue

variable [SealLaw]
variable [Finite σ] {R : Roster} {S : Shape R} {Q : Counter S σ}
variable {A : Scene (orthant σ)} {m : Seal.Mode}
    {b : Bundle U Q} {f : (A.sec m).C ⟶ b.mixFlat.C}
    {l : (A.sec m).C ⟶ b.merger.C}

lemma Revival.issue_limit (rev : b.Revival f l) (a : b.Intact f D)
    {X : (A.sec m).C.Obj}
    (u : (family U b.flat).bup.pre.Obj) (e : (family U b.flat).bup.ob u ≅ f.obj X)
    {s} (h : Q.dir.Eligible s) :
    Tendsto (fun i => (b.P i).issue b.n s (u.1 i)) U.f
      (𝓝 (Till.payroll U b.T s (l.obj X))) := by
  let z := fun i => (b.P i).issue b.n s
  have pa : Purse U b.flat (orthant σ).base z :=
    a.batch.purse (a.league.purse h) (a.flush.mono fun _ t => t.sold.tender _)
  let p := a.crew.stock.inPrint
  have val : Till.payroll U b.T s (l.obj X) = pool U b.flat z (f.obj X) :=
    congrFun (rev.payroll a h) X
  rw [val.trans ((pa.cash.take_isCharge p).iso e).symm]
  exact (pa.cash.summable p).tendsto p.valid u

open scoped NNRat
variable [Module ℚ≥0 Q.dir.desk.E] [TillLaw] [RateTheorem]

theorem Revival.film_limit (rev : b.Revival f l) (a : b.Intact f D)
    (v : Till.Fleet U b.T D)
    {X : (A.sec m).C.Obj}
    (u : (family U b.flat).bup.pre.Obj) (e : (family U b.flat).bup.ob u ≅ f.obj X)
    {s} (h : Q.dir.Eligible s) :
    Tendsto (fun i => (b.P i).film b.n D (u.1 i) s) U.f
      (𝓝 (watch Q.dir.old (Till.salary U b.T s (l.obj X)))) := by
  rw [v.watch_salary h]
  have t : Tendsto (fun i k => (b.P i).issue b.n (Q.dir.scaleGloss k s) (u.1 i)) U.f
      (𝓝 (fun k => Till.payroll U b.T (Q.dir.scaleGloss k s) (l.obj X))) :=
    tendsto_pi_nhds.mpr (fun k => rev.issue_limit a u e (h.scaleGloss v.league.direction k))
  exact ((spool D).continuous.tendsto _).comp t

end Recovery.Bundle
end OAI.NumberTheory.Langlands.LatticeModifications
