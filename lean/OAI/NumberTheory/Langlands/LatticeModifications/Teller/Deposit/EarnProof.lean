module

import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.AgeFacts
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.EarnAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.TellerWindow
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Motion
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bare.BareDock
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tooth
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Pigment
import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Team
import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Team.Scheduled

/-!
# Width runs after closing shade
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit

open PIT Emission Supply Wall Cube Bakery Filter

variable {I : Type} {R : Roster} {S : Wall.Shape R}
  [sav : Serre.Available.{0}] [st : ShadeTools] [bill : BillingLaw]

section general

variable {M : Machine I} {w : Wharf M} {v : Viewer M} {Q : Counter S w.st.F}
    {D : Deposit w.st v Q}
    (h : D.Window w)
    {n : ℕ} {Y : Fin n → I → Tokens} {E : Battery M}
    {fee : Entry I Q.Yaw} (z : fee.yaw = 0)
    (y : Schedule.SetUp w.st fee Y E)
    {f : ∀ j, StepOp (Y j) E}
    (a : D.teller.schedule.admits fee f)

include sav bill h z y a

omit st in
/-- A wide yaw-zero tuple not only pays with the salary geometry;
it pays with the full top/deep cuts. -/
lemma Window.zero_cube (x : Qty) :
    OrdKS w.st x (fun _ => (⊤ : Plate v.lamp))
      (fun _ => (⊤ : Plate v.lamp).push v.lamp.τ) f := by
  have walk := h.bills.paid fee f y a
  have team := Team.scheduled h.aboard.trim y walk.plain
  have mld := h.mild
  intro A m mark fit k
  have marks (u : Vtx n) : OrdMark w.st (x + level u • fee.width)
      (fun i => A i ∪ fill Y u i) m :=
    mark.merge mld.union
      ((team.walks mld).fill mld.union (team.trim_empty mld) u) (fit.fill u)
  have live u := h.honest.live_white (marks u).white
  have yaw (u : Vtx n) : 0 + level u • fee.yaw = 0 := by simp [z]
  have g := walk.cube x 0 (fun u => by rw [yaw]; exact live u)
  simp_rw [yaw] at g
  have hi u := h.high _ (marks u).white
  have lo u := h.low _ (marks u).white
  have rev u := complement_bounds (hi u) (h.bills.regular.kill (live u))
  exact (tooth_clone f (.of_forall fun i => (h.aboard.full i).toGood) y.rank marks
    (fun u => ⟨hi u,(rev u).1⟩) (fun u => ⟨(rev u).2,lo u⟩) k).mpr
    (g A m mark fit k)

include st

lemma Window.bare_runs {b : Viewer M} {g : Shades v.lamp b.lamp}
    (hs : g.Sound w.st) (r : Bare.Ready w.st b) :
    RunsFee w.st w.st.Open (bareOffice w.st.F b).duo
      (bareHead w.st.F) fee.width 0 (fun j => Op.ofStep (f j)) := by
  refine r.motion (fee := { fee with yaw := 0 }) f
    ⟨y.nonneg,y.approaches,y.disj,y.pay,y.rank,y.usage⟩
    (h.bills.paid fee f y a).plain ?_
  intro x _
  have top : g.Matches w.st ⊤ ⊤ := hs.mono fun _ t _ => t.matches_top _
  have dep : g.Matches w.st ((⊤ : Plate v.lamp).push v.lamp.τ) ⊥ :=
    hs.mono fun i t A => by
      change (g i).Matches (((v.lamp i).τ.app _).push ⊤) ⊥
      rw [Mor.push_top]
      exact t.matches_deep _
  exact (hs.ordKS_iff (fun _ => top) (fun _ => dep) ..).mp (h.zero_cube z y a x)

end general

include sav st bill

theorem earnLaw [Bare.Hand] : EarnLaw where
  earn h := by
    obtain ⟨g,hs⟩ := h.shade
    obtain ⟨_,v⟩ := h.age
    intro n fee Y E f z y a
    exact h.window.bare_runs z y a hs (Bare.Hand.ready
      ⟨v.aboard, fun i => (v.lamp i).dark, fun i => (v.lamp i).factor⟩)

end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit
