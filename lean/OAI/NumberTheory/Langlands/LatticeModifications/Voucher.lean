module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Gates.Reimbursement
public import OAI.NumberTheory.Langlands.LatticeModifications.PaymentPoints

import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Berth.HangarProof
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.DelayArrow
import OAI.NumberTheory.Langlands.BUP.Send

/-!
# Additional credentials

Geometric price passage along chamber rungs.

When we can already refund this price at the starting rig,
the polynomial answer is the `checkOut` on the Guest's own display.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory DG Lab _root_.Filter

namespace Scene.Passbook

private theorem delay_const {ι κ : Type} {L : Lab ι} {M : Lab κ}
    {C : DGCat} {V : Venue M} {p : Route ι κ} (F : C ⟶ V.C) (X) :
    VenueHelp.Ships V L p (fun _ => F.obj X) ((F ≫ V.delay L p).obj X) := by
  -- Constant representative; cf. DelayArrow.exec_delay.
  have b : (V.deferCat L p).bup.Bulk (fun _ => F.obj X) := by
    obtain ⟨a,c,w⟩ := (V.P.price M.base).bounded (F.obj X)
    exact ⟨⟨a,c,Eventually.of_forall fun _ => w⟩,
      ((V.deferCat L p).bid L.base 0 (F.obj X)).m, Eventually.of_forall fun _ => le_rfl⟩
  have i := (V.exec_delay L p).obj (F.obj X) ⟨_,b⟩ fun _ => ⟨DMap.objId _ _⟩
  exact ⟨⟨_,b⟩,rfl,⟨(F.objComp _ _ ≪≫ i.some).symm⟩⟩

lemma AirlineView.const {σ : Type} {L : Lab σ} {A : Scene L} {m : Seal.Mode}
    {D : ℕ} {d : Direction L} {P : A.Passbook d} {r : ℝ} [BookLaw]
    (h : P.AirlineView m D r)
    {F} (f : A.Points m P.till.home d.old P.seed r F) (X) :
    P.Ferries m r X (fun _ => F.obj X) :=
  ⟨_, f.ticket h.staffed h.toValid.license, delay_const F X⟩

end Scene.Passbook

namespace Wall.Ordnance.ChartBook

variable {R : Roster} {S : Shape R} {A : Ordnance S}

def Rung.self {σ : Type} [Finite σ] {B : A.ChartBook σ}
    {X : A.Rig} (x : B.shelf.Active X) : B.Rung x x where
  leg := .refl _
  reserved := ⟨.of_refine (Counter.Refine.nice_id (P := B.q X)), fun _ => .mk fun _ _ h => h⟩

open AG in
/-- The price route along any rung of a chamber book comes from an
actual rig arrow on widths/fees and resulting classes. -/
theorem Rung.geometry {σ : Type} [Finite σ] {d : Dial S σ}
    {X Y : A.Rig} {x : (A.alcove d).shelf.Active X} {y : (A.alcove d).shelf.Active Y}
    (i : (A.alcove d).Rung x y) (h : A.Body) :
    let P := (A.alcove d).q X
    let Q := (A.alcove d).q Y
    ∃ a : X.Arrow Y, ∀ z : P.ι → ℝ,
      let zz : Q.ι → ℝ := i.leg.map.route.vec z
      Q.width zz = P.width z ∧ Q.fee zz = a.transplant.fee (P.fee z) ∧
      Q.H zz = EPicR.pull a.transplant.map (P.H z) := by
  intro P Q
  obtain ⟨a,e⟩ := i.booked
  refine ⟨a,fun z => ?_⟩
  intro zz
  have w : Q.width zz = P.width z := by
    change rx i.leg.map.base (P.width z) = _
    rw [i.leg.base]
    exact Counter.Map.wd_id (P := P) _
  have f : Q.fee zz = a.transplant.fee (P.fee z) := by
    rw [e]
    exact Counter.Map.fee_vec _ y.healthy z
  refine ⟨w,f,?_⟩
  rw [Counter.H_apply, Counter.H_apply, w, f]
  refine Eq.trans ?_ (map_sub (EPicR.pull a.transplant.map) _ _).symm
  exact congrArg₂ (· - ·)
    (h.pull_hrz a.cell (d.width (P.width z))).symm
    ((h.ok a.cell).cl _)

namespace Gates

open PIT Emission Supply Teller _root_.Filter _root_.Topology Euler Film
open scoped CoeffNorm DepthModule

variable {F : Face} {I : Type} {K : Ac.{0}} [Tensor K]
  {T : Theme I} {x : Years K T} {p : x.Wide} {m : T.Records} {U : UFrame I}
  {b : x.Buttons} {j : ℕ → ℕ} [Serre.Available.{0}]
  {B : A.ChartBook F} {G : B.Gates U p m} {X Y : A.Rig}

variable [Deposit.TowerLaw] [Berth.HangarLaw] [BookLaw]
  (h : G.Linked b j) (s : Guest G X)
  (y : (G X).berth.Coin)

abbrev Guest.display : ((((G X).concourse s.w).sec s.c).C ⟶ y.till.home.C) :=
  (G X).berth.B.studio.look y.mint s.w.cone s.c
namespace Linked

include h

variable [CanvasLaw] [CastLaw]

omit [Berth.HangarLaw] [BookLaw] in
theorem display_points :
    ((G X).concourse s.w).Points s.c y.till.home (.id _) y.seed 1 (s.display y) :=
  have a := (h.at_gate s.active).apron s.runway
  ⟨⟨a.safe,fun hz => a.clean y s.c hz⟩, a.shows y s.c⟩

theorem displayed :
    (h.office s (.self s.active) y).Ferries s.c 1 s.obj
      (fun _ => (s.display y).obj s.obj) := by
  have t := h.journey (.self s.active)
  change (G X).Itinerary (G X) b j (.id _) 1 at t
  refine (t.view _ s.runway y s.c).const ?_ _
  change ((G X).concourse s.w).Points s.c y.till.home (Counter.Map.id _).route
    (y.seed.pre t.airway.seed) 1 (s.display y)
  rw [Counter.Map.route_id t.airway.left,t.airway.seed_id]
  exact h.display_points s y

variable [SealLaw] [ScanAPI R] [MintLaw] [Price.InitialAPI] [TillLaw]

/-- When the Guest's own rig is high enough for this price, we
can read directly on its own display. -/
theorem voucher (a : A.Body) (g : B.Scaffold)
    {n : ℕ} (eqp : y.till.Equipped n) {u : B.Prices} (hi : Refundable u X) :
    checkOut s.active (parchment eqp ((s.display y).obj s.obj)) u = s.answer j u := by
  have t := (h.recovers s a g (.self _) y (h.displayed s y) eqp hi).2
  refine Eq.trans ?_ (tendsto_nhds_unique tendsto_const_nhds t)
  have e : (Rung.self s.active).leg.map.route = .id _ :=
    Counter.Map.route_id s.active.healthy
  rw [e]
  have p {ι : Type} [Finite ι] (P : MvPolynomial ι ℂ) : P = watch (.id _) P := by
    refine rune_ext fun l => ?_
    rw [runeAt_watch,show l.map (Route.id ι).vec = l by exact List.map_id _]
    rfl
  exact p _

end Linked
end Gates
end Wall.Ordnance.ChartBook

end OAI.NumberTheory.Langlands.LatticeModifications
