module

import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
public import OAI.NumberTheory.Langlands.LatticeModifications.Till.League
public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.LiftMark
import OAI.NumberTheory.Langlands.LatticeModifications.Till.Signed
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.InPrint.SignTrace

/-!
# Pay through a merging leg
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open DG CategoryTheory Lab Collapse _root_.Filter Topology


namespace Till
variable {σ : Type} {L : Lab σ} {d : Direction L} {I : Type} {U : UFrame I}
    {T : I → Till d} {dim : ℕ}

namespace League

variable [BookLaw] [Price.InitialAPI] (v : League U T dim)
include v

theorem bridge (e) :
    ∃ m, Mark.Bridge (hall U T).bup (fun i => (T i).mark e) m :=
  let p := v.crew.stock.inPrint
  Mark.exists_bridge p.valid ((v.runs e).admits p)

private theorem sign {s : d.desk.Script} (h : d.Eligible s)
    {e a} (ha : (e,a) ∈ s) {n : ℕ} (hn : 0 < n) {m} (l : Lift U T (n • e) m) :
    (merger U T).Sign m (Venue.symbol a) (payroll U T s) := by
  let p := v.crew.stock.inPrint
  refine p.sign l (v.runs _) (v.valid.mono fun i t => t.law.self _)
    (((v.purse h).base v.crew v.ready).cash.summable p)
    (f := fun _ => Venue.symbol a) (fun _ => tendsto_const_nhds) ?_
  refine v.valid.mono fun i t => ?_
  change (T i).home.Ink _ (((1:ℝ):ℂ) • Venue.promote (.id _) _) _
  rw [Venue.promote_id,Complex.ofReal_one,one_smul]
  exact t.ink h.sound ha hn

theorem merge {S : Till d} {k} (t : S.Valid k)
    {F} (leg : (merger U T).Leg S.home d.cone (.id _) (.id _) F 1)
    (back : (hall U T).bup.Valid → ∀ e m,
      Mark.Bridge (hall U T).bup (fun i => (T i).mark e) m →
      m.BacksMap (S.mark e) F)
    {s : d.desk.Script} (h : d.Eligible s) (x : (hall U T).bup.pre.Obj) :
    Tendsto (fun i => wages T s i (x.1 i)) U.f
      (𝓝 (S.register.pay s (F.obj ((hall U T).bup.ob x)))) := by
  choose m b using v.bridge
  have bm e := back v.crew.stock.inPrint.valid e (m e) (b e)
  have showC : S.Showcase (merger U T) F :=
    ⟨v.crew.mix, le_rfl, leg, fun e => ⟨_,bm e⟩⟩
  have sig : S.Signed (merger U T) F s (payroll U T s) :=
    fun _ _ ha _ hn => ⟨_,bm _,v.sign h ha hn (b _).trace⟩
  have eq := sig.eq t showC h.sound (v.through h).isCharge
  have lim := v.tendsto h x
  rw [eq,DMap.collect_one] at lim
  exact lim

end League

theorem Valid.pay_leg [Price.InitialAPI] {R S : Till d} {k}
    (p : R.Valid dim) (q : S.Valid k)
    {F r} (leg : R.home.Leg S.home d.cone (.id _) (.id _) F r)
    (back : ∀ e, (R.mark e).BacksMap (S.mark e) F)
    {s} (h : d.desk.Sound s) (X) :
    S.register.pay s (F.obj X) = r • R.register.pay s X := by
  have showC : R.Showcase R.home (𝟙 _) :=
    ⟨p.toReady.staffed,le_rfl,fun _ _ => Chart.Quotes.identity ..,
      fun _ => ⟨_,.refl _⟩⟩
  have lic := q.toReady.staffed.license (Route.enters_id _).toSafe
  have sig : R.Signed R.home (𝟙 _) s (F.collect r (S.register.pay s)) := by
    intro e a ha n hn
    refine ⟨R.mark _,.refl _,Venue.Leg.sign leg showC.staffed lic (back _) ?_⟩
    rw [Venue.promote_id]
    exact (q.ink h ha hn).sign
  have g := sig.eq p showC h ((q.register.charge_pay h).collect F r)
  exact (F.collect_eq_iff_forall _ _ (leg d.cone.zero_mem_ctube).pos.ne').mp
    (g.trans (p.register.charge_pay h).collect_id) X

end Till
end OAI.NumberTheory.Langlands.LatticeModifications
