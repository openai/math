module

public import OAI.NumberTheory.Langlands.LatticeModifications.Multiplex
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Stable.BountyFunds
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Welcome
import OAI.NumberTheory.Langlands.BenchFare
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Proof of interoperability for paying movies

Rune argument adapted from our `ScaleTravel.lean`. Here we need
its calculation part but the wage credential can be proven by more
than one method; travel is not necessarily through a single ticket.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory DG _root_.Filter _root_.Topology _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Euler
open scoped CoeffNorm

section

open Film Wall Wall.Ordnance

private lemma via {σ : Type} [Finite σ] {P : ℕ → MvPolynomial σ ℂ}
    {D} (d : ∀ n, (P n).totalDegree ≤ D) {q}
    (h : ∀ l, Tendsto (fun n => runeAt 0 l (P n)) UFrame.omega.f (𝓝 (runeAt 0 l q))) :
    Tendsto P UFrame.omega.f (𝓝 q) := by
  have e : spool D (fun l => runeAt 0 l q) = q :=
    rune_ext (rune_spool (.of_forall d) h)
  rw [← e]
  exact tendsto_spool (.of_forall d) h

namespace Wall.Ordnance.ChartBook.Stand.Cinema

variable {R : Roster} {S : Wall.Shape R} {A : Ordnance S}
    {σ : Type} [Finite σ] {b : A.ChartBook σ}
    {R' : Roster} {T : Wall.Shape R'} {B : Ordnance T}
    {τ : Type} [Finite τ] {d : B.ChartBook τ}
    {r : A.Call → B.Call → Prop} {f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)}
    {k : ℝ}
    [BookLaw] [SealLaw] [TillLaw] [Collapse.RateTheorem]
    {P : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Scene (orthant σ)} {Q : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Scene (orthant τ)}
    {m n : Seal.Mode} {d₁ d₂ : ℕ}
    {a : b.Stand P} {c : d.Stand Q}
    (h : a.Cinema m d₁) (v : c.Cinema n d₂)
    {X : (P.sec m).C.Obj}

include h v

private theorem panTransfer {Y : ℕ → (Q.sec n).C.Obj}
    (duet : (a.bounty m).Duet r f (c.bounty n) fun w z =>
      (Q.sec n).Through (Route.ofRat f (orthant σ).base) w →
      Tendsto (fun i => w (Y i)) UFrame.omega.f (𝓝 ((k : ℂ) • z X))) :
    Matinee.Pan r f k (a.matinee m d₁ X) (fun i => c.matinee n d₂ (Y i)) := by
  intro p I J si sj i j s e
  apply via (D := d₂) (fun _ => (watch_degree ..).trans (Film.degree _ _))
  intro l
  rw [map_smul, (h.matinee_valid X).reflects si (i.eligible e)]
  have u : p.q.dir.Eligible (p.q.dir.scaleGloss l s) := e.scaleGloss p.healthy.valid l
  have t := duet i j u (v.pays.through_quote j u)
  rw [i.pass.scaleGloss, j.pass.scaleGloss, Route.ofRat_id,
    show l.map (Route.id _).vec = l from List.map_id l] at t
  refine t.congr' (.of_forall fun w => ?_)
  dsimp only
  rw [runeAt_watch, map_zero]
  exact ((v.matinee_valid (Y w)).reflects sj (j.eligible e) _).symm

theorem panDirect {F : (P.sec m).C ⟶ (Q.sec n).C}
    (pos : 0 < k)
    (duet : (a.bounty m).Delivers r f (c.bounty n) F k)
    {Y} (iso : F.obj X ≅ Y) :
    Matinee.Pan r f k (a.matinee m d₁ X) (fun _ => c.matinee n d₂ Y) := by
  refine h.panTransfer v (Y := fun _ => Y) ?_
  intro _ _ _ _ _ i j _ e t
  rw [← duet i j e, DMap.collect_apply, Complex.coe_smul, smul_inv_smul₀ pos.ne',
    t.isCharge.iso iso]
  exact tendsto_const_nhds

private theorem panDeferred
    (lic : (Q.sec n).License (orthant σ) (.ofRat f))
    {F : (P.sec m).C ⟶ ((Q.sec n).defer (orthant σ) (.ofRat f)).C}
    (pos : 0 < k)
    (duet : (a.bounty m).Duet r f (c.bounty n) fun w z =>
      F.collect k ((Q.sec n).late (orthant σ) (.ofRat f) w) = z)
    {Y} (ships : VenueHelp.Ships _ _ _ Y (F.obj X)) :
    Matinee.Pan r f k (a.matinee m d₁ X) (fun i => c.matinee n d₂ (Y i)) := by
  refine h.panTransfer v ?_
  intro _ _ _ _ _ i j _ e t
  rw [← duet i j e, DMap.collect_apply, Complex.coe_smul, smul_inv_smul₀ pos.ne']
  exact VenueHelp.money lic ships t

end Wall.Ordnance.ChartBook.Stand.Cinema
end

open Supply Lander Author
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p}
    {I : Type} {U : UFrame I}
    {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
    [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {D : Vox R p C} {x : Tape P D} {H : Fleet R p}
    {b : Album x U} {border : Legend.Patch l}
    [Serre.Available.{0}]

namespace Author.Album

open Snap Wall

section

variable [BookLaw] [SealLaw] [TillLaw] [Collapse.RateTheorem]

theorem Airworthy.multiplex (h : b.Airworthy border)
    (cine : ∀ {a : b.Snap} {p₀ : a.Photo}, p₀.Admitted border →
      ∀ c, p₀.stand.Cinema c S.clock.totalDim) :
    b.Multiplex border where
  toAirworthy := h
  cinema := cine
  reels {f g j J} a a' lane lane' tempo sub slots slots' runs c := by
    obtain ⟨ψ, t⟩ := h.flies a a' lane lane' tempo sub slots slots' runs c
    have smaller := lane'.mono sub lane.nonempty
    have lic := t.sale.license
    refine ⟨ψ, t, ?_, ?_, ?_, ?_, ?_⟩
    · intro Z
      have := t.bridge.iso
      exact ⟨_, ⟨(ψ.hCounit).app Z⟩⟩
    · intro X Z e _ _ _ _ act act'
      exact (cine (lane.admitted act) c).panDirect (cine (smaller.admitted act') c)
        t.bridge.passport.pos (t.bridge.delivers act act') e
    · intro _ _ Z
      exact VenueHelp.ships lic _
    · intro θ X Z Y tk i y
      obtain ⟨p, travel⟩ := t.rides_with tk
      have ship : VenueHelp.Ships _ _ _ Y ((ψ ≫ θ).obj X) := by
        obtain ⟨y, eq, ⟨e⟩⟩ := y
        exact ⟨y, eq, ⟨e ≪≫ (DMap.objComp ψ θ X ≪≫ θ.h.mapIso i).symm⟩⟩
      constructor
      · intro z hz
        rw [← (p.quotes hz).fare X]
        exact VenueHelp.fare lic ship hz
      · intro _ _ _ _ _ _ act w eq
        exact (cine (lane.admitted act) c).panDeferred
          (cine (joint_admitted lane' slots' w eq) c)
          lic p.pos (travel act w eq) ship
    · intro X Z adm i
      obtain ⟨p, travel⟩ := t.nondelayed adm
      let e := DMap.objComp ψ (a'.enter f g c) X ≪≫ (a'.enter f g c).h.mapIso i
      constructor
      · intro z hz
        rw [← (p.quotes hz).fare X, ← Chart.fare_iso _ _ e]
        exact tendsto_const_nhds
      · intro _ _ _ _ _ _ act w eq
        exact (cine (lane.admitted act) c).panDirect
          (cine (joint_admitted lane' slots' w eq) c)
          p.pos (travel act w eq) e

end

open scoped Film.DepthModule

theorem Airworthy.cinema (h : b.Airworthy border) {a : b.Snap} {p₀ : a.Photo}
    (ad : p₀.Admitted border) (c)
    (equip : ∀ X, (p₀.deposit X).Fits b.run.buttons (fun _ => S.clock.totalDim) →
      (p₀.passbook X).till.Equipped (p₀.g.light (fun _ => S.clock.totalDim))) :
    p₀.stand.Cinema c S.clock.totalDim := by
  have service := h.service a ad.lane
  have page : p₀.Page (fun _ => S.clock.totalDim) := service.page _ ad.active
  have lt := service.lights c
  have eq : (p₀.g.light (fun _ => S.clock.totalDim)) = S.clock.totalDim := by
    rw [Face.light, ad.active.slots, Finset.sum_singleton]
  rw [← eq]
  refine ⟨?_, fun u => equip _ (page.fits _ u.ok), page.pays _, lt.ready, lt.staffed⟩
  intro _ u
  have s := page.sends _ u.ok
  exact ⟨s.valid _, lt.ready, lt.staffed, s.sold _⟩

end Author.Album
end OAI.NumberTheory.Langlands.LatticeModifications
