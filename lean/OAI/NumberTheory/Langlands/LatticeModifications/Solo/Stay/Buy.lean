module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Procurement.Issue
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Delight
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Loan
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Delight.Autograph

/-!
# Paying for a local mask bond at a station

The low Era lemma `Deal.localize` calls for Swatches on valid buoys.
With solver kits, every valid buoy rides a swell. Thus we may petition
`KSAll` obtained in the Horizon squeeze.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay
open ArithmeticIntersections Arith Supply Emission ArithmeticShtukas Gig Choreo Cuisine Tide

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S} (P : Solo.Stay W) {a : S.QuakeShape} (t : Terrain P.l fun _ => a)
  (θ : Tune P.l a) (j : ℚ) {I : Type} (U : UFrame I)

variable {P t θ j U}
  {d : Deck U} {m : (P.seat.script.theme I).Records}

variable {D : Daylight S}

private lemma raise [Legation.Airport W] (g : Delight W D) (srv : P.toDonor.SelfService)
    [U.CI] (h : P.Scene t θ j D) (k : (P.pulp t).RankDeck θ.pair.face d m) (y : P.Suit) :
    ∃ s, P.Curtain t θ j U d m y s := by
  have vy : ((P.pulp t).mirror y).Viable := srv.single y (h.vi.toFits.mirror y)
  have hy : (P.shadow t y).Scene t θ j D := ⟨h.sky,vy,h.pos⟩
  have ky := k.mirror h.vi y
  obtain ⟨s,b,_⟩ := g.single hy ky
  have rd : Ready U (P.seat.dials I) (Gig.Seat.dim S) θ.pair m :=
    ((h.patron k).ready g.shoulder (g.backs h.vi k).seated).1
  have jump := Legation.Airport.jumps (P.pulp t) y
  have air : ((P.pulp t).jump y U).Air (P.seat.dials I) ((P.shadow t y).seat.dials I)
      (Gig.Seat.dim S) θ.pair.face m ((P.pulp t).project m) 1 := by
    obtain ⟨_,ax⟩ := rd.xy.age
    obtain ⟨_,ay⟩ := b.claim.ready.xy.age
    exact ⟨jump.ignited U, ax.grown, ay.grown,
      (P.pulp t).jump_links y U m, (P.pulp t).project_rate U m _⟩
  exact ⟨s,k,rd,vy,b,jump,k.hit h.vi jump,air,Gig.air_plug air⟩

theorem procure [Legation.Airport W] (g : Delight W D)
    (srv : ∀ P : Donor W, P.SelfService) : Procurement W D where
  mirror {P} _ _ _ _ _ _ _ _ _ h k := by
    obtain ⟨y⟩ := (srv P.toDonor).suit
    exact ⟨y,raise g (srv _) h k y⟩
  issue {P a t θ j I U d m y s} h {C} ks := by
    have := h.booked.ci
    have := g.solver
    have b := h.booked.claim
    have bill := Deal.air h.ready b.ready h.air h.plug (Worth.Mask S)
    have paint : ∀ Ω, C.Allows Ω → Swatch h.plug (θ.high j).Wide s Ω := by
      intro Ω ok z w high
      obtain ⟨_,sw⟩ := bill.floats.1 z w
      obtain ⟨k,hk⟩ := ks Ω ok _ high sw
      exact ⟨k, fun _ => hk _ _ _ _⟩
    obtain ⟨r,ac,hi,go,c⟩ := bill.localize b.lo b.active b.high b.good paint
    exact ⟨r,⟨h.rank,h.booked.ci,h.ready,b.lo,ac,hi,go,.inr ⟨_,_,h,c⟩⟩,c⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay
