module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.ReturnFlight
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.SoldAt.Redeem

/-!
# Return by lobby iso
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory DG Lab _root_.Filter _root_.Topology

namespace Scene.Passbook.Relay

variable [BookLaw] [SealLaw]
  {σ : Type} {L : Lab σ} {d : Direction L}
  {A B : Scene L} {P : A.Passbook d} {Q : B.Passbook d}
  {i : Graph.Map A.seed B.seed} {c : Seal.Mode}

theorem points (h : P.Relay Q i (.id _) (.id _) 1 c)
    (k : B.Ready) (b : (B.sec c).Staffed) :
    ∃ F, A.Points c (B.sec c) (.id _) ((B.gen c).pre i) 1 F :=
  ⟨_, h.sold.points h.ready h.staffed (k.seated _) b
      (Chart.admits _ (Route.enters_id _))⟩

theorem return_echo (h : P.Relay Q i (.id _) (.id _) 1 c)
    {F} (p : A.Points c (B.sec c) (.id _) ((B.gen c).pre i) 1 F)
    [IsIso F] (X) :
    Q.Echo P (.id _) (.id _) 1 c X (pure ((inv F).h.obj X)) where
  neBot := inferInstance
  fare e := by
    have k := p.toPassport.inv
    rw [inv_one] at k
    rw [← (k.quotes e).fare X]
    exact tendsto_pure_nhds _ _
  bill e := by
    have t := h.through e
    have a := (p.tender h.staffed h.license t).unique h.ready h.license t (h.tender e)
    have k := t.isCharge.inv_collect F (r := 1) one_ne_zero
    rw [a,inv_one,Desk.Hom.script_id] at k
    rw [← DMap.collect_eq_iff_forall _ _ _ one_ne_zero |>.mp k X,Desk.Hom.script_id]
    exact tendsto_pure_nhds _ _

end Scene.Passbook.Relay

namespace Teller.Deposit

open Wall PIT Emission Supply

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} {x : Years K T}
  {U : UFrame I} {p : x.Wide} {b : x.Buttons} {j : ℕ → ℕ}
  {R : Roster} {S : Wall.Shape R}
  {F : Face} {m n : T.Records} {P : Counter S F}
  {D : Deposit (m.station U F) (x.wide p m) P}
  {E : Deposit (n.station U F) (x.wide p n) P}

variable [TowerLaw] [Berth.HangarLaw] [BookLaw] [SealLaw] [Price.InitialAPI]

theorem LiftOff.back (e : D.LiftOff E (.id _) 1) (l : D.Airport b j) (t : E.Airport b j)
    (iso : ∀ {w}, P.Runway w → ∀ c φ,
      (D.concourse w).Points c ((E.concourse w).sec c) (.id _)
        (((E.concourse w).gen c).pre (e.airway l t).seed) 1 φ → IsIso φ) :
    E.Hear D b j (.id _) 1 where
  source := t
  target := l
  incl := (e.airway l t).incl
  dim := rfl
  signal {w} u := by
    refine ⟨w,u,fun y y' => ?_⟩
    have a := e.airway l t
    have s : (Counter.Map.id P).route.Safe w.cone w.cone := by
      rw [Counter.Map.route_id a.left]
      exact (Route.enters_id _).toSafe
    rw [Counter.Map.route_id a.left,Counter.Map.deskHom_id a.left]
    refine ⟨.refl _,fun c X => ?_⟩
    have h := e.relay l t u a y' y u s c
    rw [Counter.Map.route_id a.left,show a.hom = .id _ from Counter.Map.deskHom_id a.left] at h
    have v := (t.apron u).flights
    obtain ⟨φ,p⟩ := h.points v.ready (v.staffed c)
    have := iso u c φ p
    exact ⟨_,h.return_echo p X⟩

end Teller.Deposit

end OAI.NumberTheory.Langlands.LatticeModifications
