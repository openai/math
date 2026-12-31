module

public import OAI.NumberTheory.Langlands.LatticeModifications.HatchTower
public import OAI.NumberTheory.Langlands.LatticeModifications.HatchStadium

import OAI.NumberTheory.Langlands.LatticeModifications.Stairs

/-!
# Clearing flights

Use the paired probes of the angle, here on every ray
of the specified board, to make the TillLink (and
in passing to check that on that board the teller is On,
including probe coverage). This price comparison is the
source of both the transfer and its growth rate.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit

open Lab Wall PIT Emission Supply

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} {x : Years K T}
  {U : UFrame I} {p : x.Wide} {b : x.Buttons} {j : ℕ → ℕ}
  {R R' : Roster} {S : Wall.Shape R} {S' : Wall.Shape R'}
  {F G : Face} {m n : T.Records} {P : Counter S F} {Q : Counter S' G}
  {D : Deposit (m.station U F) (x.wide p m) P}
  {E : Deposit (n.station U G) (x.wide p n) Q}

lemma corner_wait (p₀ : P.Healthy) : D.corner (.id _) = D.shell (x.wharf m U F) := by
  unfold corner Shell.restrict
  rw [Counter.Map.yaw_still p₀]
  rfl

namespace LiftOff

variable [Serre.Available.{0}] (l : D.Fits b j) (t : E.Fits b j)
  {g : Counter.Map P Q} {r : ℝ} (e : D.LiftOff E g r)

include l t e

lemma path [DayLaw] : D.Airway E g where
  incl := e.angle.right
  left := e.angle.center
  right := t.healthy
  stage := (l.age.choose_spec.sale .finite t.age.choose_spec e.rise).includes

variable [DepositLaw] (a : D.Airway E g)

include a

lemma welcomed [PierLaw] [LoginLaw] [SwitchgearAPI] :
    Nonempty (Welcome (M := x.machine m) (R := (x.machine n).R)
      D.paint.bill E.paint.bill g.yaw.toAddMonoidHom) := by
  have h₀ : (D.corner (.id _)).Opened (F.light j) := by
    rw [corner_wait a.left]
    exact (PierLaw.pad l).1
  have h := e.angle.right_welcome h₀ t.served a.stage
  rw [corner_wait a.left] at h
  exact h

open Parlay

variable {w : Plank P.ι} (u : P.Runway w)

include u

lemma rigged :
    Clearance.Rigged D.paint E.paint g.yaw.toAddMonoidHom r
      (wheelhouse I P (fun i : w.Ray => i.1)) where
  src := l.served.polished.basic
  dst := t.served.polished.basic
  setup := l.served.polished.toSetup
  rise := e.rise
  clock := ⟨_,_,_,l.age.choose_spec⟩
  years := t.age.choose_spec.sound
  ray i := by
    obtain ⟨s,z,c,h,f,y⟩ := clearing l t e.angle a.stage.covers
      (fun i : w.Ray => i.1) (fun i => u.live _ i.2) i
    rw [Counter.Map.yaw_still a.left] at h
    exact ⟨s,z,c,h,f,y⟩

omit t e a [DepositLaw] in
lemma span : Spans (compass D.paint.head (wheelhouse I P (fun i : w.Ray => i.1)))
    w.cone D.paint.head.cone := by
  change Spans (compass P.ledger.heading _) w.cone P.cone
  rw [wheelhouse_compass]
  exact ⟨u.full.stencil.covers,
    .of_maps fun _ h => u.tube l.healthy (u.full.stencil.enters.maps h)⟩

variable [Clearance.Law]

lemma equipped : D.berth.Apron w.cone (F.light j) where
  on := l.served.on_
  paid := l.served.paid
  tube := u.tube l.healthy
  polished := by
    let := Fintype.ofFinite w.Ray
    obtain ⟨_,_,_,h,_⟩ := Clearance.Law.runs (e.rigged l t a u) a.stage
      (fun _ h => a.incl.good.yaw_mem a.right h)
    have src := l.served.polished
    have sw := span l u
    exact ⟨src.toStocked.production h.calibrated.pencil sw.enters sw.covers,src.switch⟩

variable [PierLaw] [LoginLaw] [SwitchgearAPI]

lemma flight {L} (h : g.route.Safe w.cone L) :
    D.berth.Flight E.berth w.cone L a.hom a.seed r where
  zero := (a.incl.pass a.left a.right).at_zero
  safe := (a.incl.pass a.left a.right).finance
  apron := h
  gangway := (Shell.gangway E (D.shell (x.wharf m U F)) a.incl a.right a.stage :)
  link := by
    let := Fintype.ofFinite w.Ray
    have hlink := (e.rigged l t a u).link l.served.polished.toStocked t.served.polished.toStocked
      (e.welcomed l t a).some (span l u) _
      (fee_route a.incl t.healthy _ (wheelhouse_support _)) a.stage
      (fun _ h => a.incl.good.yaw_mem a.right h)
    exact hlink

end LiftOff

theorem towerLaw [DayLaw] [DepositLaw] [Clearance.Law] [PierLaw] [LoginLaw] [SwitchgearAPI] :
    TowerLaw where
  cleared l t e := by
    have a := e.path l t
    exact ⟨a,fun u => e.equipped l t a u,fun u => e.flight l t a u⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit
