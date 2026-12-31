module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Ready.BandTicket
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook.Valid.Issue
public import OAI.NumberTheory.Langlands.LatticeModifications.Till.Showcase
import OAI.NumberTheory.Langlands.LatticeModifications.Till.Signed
import OAI.NumberTheory.Langlands.LatticeModifications.PaymentBudget
import OAI.NumberTheory.Langlands.LatticeModifications.WidenPin
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Comparing script readings across width
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook

open Lab Widen DG CategoryTheory Collapse

variable {σ : Type} {L : Lab σ} {d : Direction L}
    {A B : Scene L} {P : A.Passbook d} {Q : B.Passbook d}
    {m n : Seal.Mode} {a b : ℕ} {i : Graph.Map A.seed B.seed}
    {M : Lab d.desk.ι} {V : Venue M} {s : d.desk.Script}
    {F : V.C ⟶ P.till.home.C} {G : V.C ⟶ Q.till.home.C}
    {r : ℝ}

lemma checksum [Price.InitialAPI]
    (p : P.Valid m a) (q : Q.Valid n b) (hs : d.desk.Sound s)
    (f : P.till.Showcase V F)
    (g : V.Leg Q.till.home M (.id _) (.id _) G r)
    (meet : ∀ c, ∃ k, Mark.BacksMap k (P.till.mark c) F ∧ k.BacksMap (Q.till.mark c) G) :
    F.collect 1 (P.till.register.pay s) = G.collect r (Q.till.register.pay s) := by
  have lic : Q.till.home.License M (.id _) :=
    q.license.toStaffed.license (f.license p.valid.toReady).safe
  refine (Till.Signed.eq ?_ p.valid f hs ((q.valid.register.charge_pay hs).collect G r)).symm
  intro e t w j hj
  obtain ⟨k,x,y⟩ := meet (j • e)
  refine ⟨k, x, g.sign f.staffed lic y ?_⟩
  rw [Venue.promote_id]
  exact (q.valid.ink hs w hj).sign

/-- Width preservation for script pay, through a common narrower venue. -/
lemma width_issue [Price.InitialAPI] [BookLaw] [SealLaw]
    (l : A.Ready) (l' : B.Ready)
    (p : P.Valid m a) (q : Q.Valid n b) (hs : d.Eligible s)
    (t : A.SoldAt m P.till.home d.old P.seed 1)
    (t' : B.SoldAt n Q.till.home d.old Q.seed 1)
    {θ} (w : (A.bedplate m).Widening ((B.bedplate n).pre i) r θ)
    (safe : d.old.Safe L M)
    (f : P.till.Showcase V F)
    (g : V.Leg Q.till.home M (.id _) (.id _) G r)
    (meet : ∀ c, ∃ k, Mark.BacksMap k (P.till.mark c) F ∧ k.BacksMap (Q.till.mark c) G)
    {x : A.seed.Rep V.C.Obj} (j : Nonempty (x.post F.h ≅ P.seed))
    (k : Banded (Q.seed.pre i) (x.post G.h)) :
    θ.collect r (Q.issue n s) = P.issue m s := by
  let := p.finite
  have v := f.staffed.license safe
  have f' : V.Leg P.till.home L d.old d.old F 1 :=
    fun _ hz => f.leg (safe.maps_closed hz)
  have g' : V.Leg Q.till.home L d.old d.old G r :=
    fun _ hz => g (safe.maps_closed hz)
  have sq := checksum p q hs.sound f g meet
  have up := p.valid.register.through_old hs
  have dn := q.valid.register.through_old hs
  have sold : A.SoldAt m V d.old x 1 := by
    apply (l.soldAt_leg v p.license f').mpr
    simpa only [mul_one] using t.of_iso j.some.symm
  refine l.banded_tender l' w q.license k ?_ t' dn ?_ (q.tender s)
  · rw [mul_comm]
    exact (l.soldAt_leg v q.license g').mp sold
  · apply (l.tender_leg v q.license g' dn).mp
    rw [← sq]
    exact (l.tender_leg v p.license f' up).mpr ((p.tender s).of_iso j.some.symm)

end OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook
