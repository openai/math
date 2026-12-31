module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Accrue
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Stamp.Shares
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Price
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge

/-!
# Through every spine credential

Stronger forms of booked accrual:
* Every pair of representatives, Gear kernel and raw donor,
  passes Shares; moreover this test characterizes the Gear kernel.
* At **positive mass**, Shares also characterizes representing
  the raw donor gift.
* Through Shares one can take an image **in the seat**, of
  a raw cut there.

These lemmas aid simultaneous comparison across donors.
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

open Stamp Stereo Almanac Filter _root_.Topology Anchor

local notation "X" => Years.harbor (P.seat.years I) U θ.pair.face m

variable {z : Buoy I W.bg.N.op}

variable {r : (P.role d m).sheets}
variable [SprintKit] [Lander.PrintedKit]

theorem Booked.shares_vote (h : P.Booked t θ j U d m r)
    (v : P.Scene t θ j D)
    (hz : z.Valid X) (hi : (θ.high j).Wide z.fare)
    {Ω p} (e : Earned P t θ j U m z Ω p)
    (x : (Stamp.radio P m z).Domain) :
    Shares P U m z (Stamp.neg P m z x) p ↔
    ((Stamp.radio P m z).table U).vote x = r.k z.fare (z.batch X) Ω := by
  obtain ⟨_,_,mass⟩ := hz.swell h.claim.ready.xy
  obtain ⟨q,due⟩ := h.exists_earned hz hi Ω
  have g := (h.price v hz mass).forward e due
  rw [h.recovers v hz hi due, ← Stamp.shares_image]
  exact ⟨fun b => b.congr g, fun b => b.congr g.symm⟩

theorem Booked.shares_earned (h : P.Booked t θ j U d m r)
    (v : P.Scene t θ j D)
    (hz : z.Valid X) (hi : (θ.high j).Wide z.fare)
    {Ω x} (e : ((Stamp.radio P m z).table U).vote x = r.k z.fare (z.batch X) Ω)
    {c : ℝ} (pos : 0 < c)
    (mass : Tendsto (fun i => (P.seat.years I i).rank (z.aux i) *
      (m.station U θ.pair.face).unit z.mark i) U.f (𝓝 c))
    (p) :
    Shares P U m z (Stamp.neg P m z x) p ↔
    Earned P t θ j U m z Ω p := by
  refine ⟨fun b => ?_,fun earn => (h.shares_vote v hz hi earn x).mpr e⟩
  obtain ⟨q,due⟩ := h.exists_earned hz hi Ω
  have g := b.like ((h.shares_vote v hz hi due x).mpr e)
  exact (h.price v hz mass).backward
    (div_pos pos (pow_pos (P.pulp t).vol_pos _)) due g.symm

theorem Booked.exists_image (h : P.Booked t θ j U d m r)
    (v : P.Scene t θ j D)
    (hz : z.Valid X) (hi : (θ.high j).Wide z.fare)
    {Ω x} (e : ((Stamp.radio P m z).table U).vote x = r.k z.fare (z.batch X) Ω) :
    ∃ p, Like U (Stamp.neg P m z x) (image P m z p) ∧
      Earned P t θ j U m z Ω (convertRank P m z p) := by
  obtain ⟨q,due⟩ := h.exists_earned hz hi Ω
  exact ⟨q,(h.recovers v hz hi due x).mp e,due⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay
