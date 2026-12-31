module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Stitch
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Bond
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Invoice
import OAI.NumberTheory.Langlands.LatticeModifications.StitchingTint
import OAI.NumberTheory.Langlands.LatticeModifications.StitchingStation
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# The arithmetic contact accrual theorem

Pull back at a stationary appointment: a booked recipe accrues
the actual arithmetic masking rectangles on every promoted sticker.

In a mirroring, accrual is equivalent to representing the promoted
kernel of the mirror recipe through the jump lens on *this* sticker.
In particular such an accrual exposes KS inputs; and bonded recipes
actually accrue at allowed masks.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay
open ArithmeticIntersections Arith Supply Emission ArithmeticShtukas Gig Choreo Cuisine Tide

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S} {P : Solo.Stay W} {a : S.QuakeShape} {t : Terrain P.l fun _ => a}
  {θ : Tune P.l a} {j : ℚ} {I : Type} {U : UFrame I} {D : Daylight S}

variable {d : Deck U} {m : (P.seat.script.theme I).Records}
  {r : (P.role d m).sheets} {C : Worth.Patch S}
  {y : P.Suit} {s : ((P.shadow t y).role d ((P.pulp t).project m)).sheets}

local notation "X" => Years.harbor (P.seat.years I) U θ.pair.face m

variable [SprintKit] [Lander.PrintedKit]

theorem Booked.accrues (h : P.Booked t θ j U d m r)
    (v : P.Scene t θ j D) {z : Buoy I W.bg.N.op}
    (hz : z.Valid X) (hi : (θ.high j).Wide z.fare)
    (Ω) :
    P.Accrues t θ j U m z Ω (r.k z.fare (z.batch X) Ω) := by
  obtain ⟨x,hx⟩ := ((Stamp.radio P m z).table U).surjective hz.holds (r.k z.fare (z.batch X) Ω)
  obtain ⟨p,l⟩ := h.exists_earned hz hi Ω
  exact ⟨x,hx,_,l,(Stamp.shares_image ..).mpr ((h.recovers v hz hi l x).mp hx)⟩

theorem Curtain.accrues_iff (h : P.Curtain t θ j U d m y s)
    (v : P.Scene t θ j D) {z : Buoy I W.bg.N.op}
    (hz : z.Valid X) (hi : (θ.high j).Wide z.fare)
    (Ω k u) :
    let Y := ((P.shadow t y).seat.years I).harbor U θ.pair.face ((P.pulp t).project m)
    P.Accrues t θ j U m z Ω k ↔
      Paints h.plug.flash.left (Flash.right (.id U) Y.H)
        (((z.strip u).place h.plug).total hz.holds) k (s.k z.fare (z.batch Y) Ω) := by
  intro Y
  have w := h.valid_shadow hz
  constructor
  · rintro ⟨x,rfl,p,l,b⟩
    obtain ⟨x',g,pnt⟩ := h.tint_vote hz u x
    let p' : Stamp.Rank (P.shadow t y) ((P.pulp t).project m) z := fun i => p ⟨i,()⟩
    have base := (Stamp.shares_suit y _ _).mp b
    have eq := (h.booked.recovers (h.scene v) w hi (Ω := Ω) (p := p') l x').mpr
      (Filter.Tendsto.congr' (g.mono fun _ e => congrArg (dist · _) e) base)
    exact eq ▸ pnt
  · obtain ⟨x,rfl⟩ := ((Stamp.radio P m z).table U).surjective hz.holds k
    obtain ⟨x',g,pnt⟩ := h.tint_vote hz u x
    obtain ⟨p',l⟩ := h.booked.exists_earned w hi Ω
    intro f
    have base := (h.booked.recovers (h.scene v) w hi l x').mp
      ((Flash.right_scales _ _).faithful_one.sub_injective (Eq.trans (Eq.symm pnt) f))
    exact ⟨x,rfl,_,l,(Stamp.shares_suit y _ _).mpr
      (Filter.Tendsto.congr' (g.mono fun _ e => congrArg (dist · _) e.symm) base)⟩

theorem Bond.accrues (h : P.Bond t θ j U d m r C)
    (v : P.Scene t θ j D) {z : Buoy I W.bg.N.op}
    (hz : z.Valid X) (hi : (θ.high j).Wide z.fare)
    {Ω} (allow : C.Allows Ω) :
    P.Accrues t θ j U m z Ω (r.k z.fare (z.batch X) Ω) := by
  rcases h.back with e | ⟨y,s,f,c⟩
  · exact e.2.accrues v hz hi Ω
  obtain ⟨_,sw,-⟩ := hz.swell h.ready.xy
  let u : (((P.pulp t).jump y U).calendar.harbor θ.pair.face m ((P.pulp t).project m)).Band :=
    ⟨_,fun _ => id,f.plug.whole⟩
  apply (f.accrues_iff v hz hi Ω _ u).mpr
  exact Eq.trans (c (z.strip u) hi sw hz.holds Ω)
    (congrArg _ (congrArg (s.k _ _) allow))

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay
