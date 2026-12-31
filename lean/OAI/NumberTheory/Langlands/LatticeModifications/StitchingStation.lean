module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Stamp.Shares
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Booked
public import OAI.NumberTheory.Langlands.LatticeModifications.StitchingAudit
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Checkout.Funding
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Scene.SoloCred
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge

/-!
# Recovering the booked kernel at the seat

Between station price rate and the sticker stipend, the peg
is the square of the stationary displacement. Hence recovery at
the prescribed local masked budget.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Shot
open Supply

lemma rdist_tag {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
    (z : Shot E S) {Z} (p q : Sb (z.load Z)) :
    rdist (z.port.tag p) (z.port.tag q) = rdist p q := by
  have aux (x y : Sb (z.load Z)) : gap (z.port.tag x) (z.port.tag y) = gap x y :=
    congrArg₂ (· - ·) (z.rk_tag x) (z.rk_tag (x ⊓ y))
  rw [rdist, rdist, aux, aux]

end OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Shot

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

local notation "K" => Gig.Seat.series (P.role d m) θ.pair
local notation "M" => Gig.Office.meeting (P.office t U) θ j

omit [VelocityKit] [Serre.Available] in
lemma stamp_meets : (K).Meets z := by
  intro i x y
  exact (congrArg _ (P.seat.sys.toOp_sup ..)).trans (P.seat.dress.direct.base.app_inf ..)

omit [Serre.Available] in
theorem stamp_reads_iff (Ω) (p : Rank P m z) :
    (K).Reads M z.toSticker Ω p ↔ Earned P t θ j U m z Ω (convertRank P m z p) := by
  have eq : ((K).diary M z.toSticker).lift p = convertRank P m z p :=
    funext fun i => congrFun (Mission.lift_stationary _ _ _) _
  rw [← eq]; exact Iff.rfl

theorem Booked.exists_earned (h : P.Booked t θ j U d m r)
    (hz : z.Valid X) (hi : (θ.high j).Wide z.fare) (Ω) :
    ∃ p, Earned P t θ j U m z Ω (convertRank P m z p) := by
  obtain ⟨p,e⟩ := h.claim.resonates.collects z.toSticker ⟨hi,hz.focal⟩ Ω
  exact ⟨p,(stamp_reads_iff (d := d) ..).mp e⟩

variable [SprintKit]

omit [Serre.Available] in
lemma Scene.face_rate (v : P.Scene t θ j D) (rank : (P.pulp t).RankDeck θ.pair.face d m)
    {f : Face} (sub : f ⊆ P.face) (hf : z.toSticker.Focal (m.station U f)) :
    Tendsto (fun i => (K).stipend z.toSticker i / t.unit W.bg.gears (word P m z i))
      U.f (𝓝 (P.vol ^ f.slots.card)) := by
  have peg := ((v.cred rank).checkout v.pos).calibrate (o := P.out)
    («K» := { (K) with f }) rank.under (v.vi.toFits.fueled U) rank.ok sub hf
  exact peg

omit [Serre.Available] in
lemma Scene.rate (v : P.Scene t θ j D) (rank : (P.pulp t).RankDeck θ.pair.face d m)
    (hf : z.toSticker.Focal (K).st) :
    Tendsto (fun i => (K).stipend z.toSticker i / t.unit W.bg.gears (word P m z i))
      U.f (𝓝 (P.vol^2)) := by
  have card : (K).f.slots.card = 2 :=
    (congrArg Finset.card v.sky.pair.slots).trans (Finset.card_pair v.sky.pair.ne)
  rw [← card]
  exact v.face_rate (z := z) rank rank.sub hf

lemma Booked.good_stamp (h : P.Booked t θ j U d m r)
    (hz : z.Valid X) (hi : (θ.high j).Wide z.fare)
    (v : P.Scene t θ j D) :
    ((K).diary M z.toSticker).Good U ((K).stipend z.toSticker) (P.vol^2)
      ((θ.dial j).price t z.fare) := by
  obtain ⟨_,g⟩ := h.claim.resonates.audited z.toSticker ⟨hi,hz.focal⟩
  refine ⟨⟨g.calib.works, pow_pos (P.pulp t).vol_pos 2,g.calib.charge,?_⟩,g.redeemed⟩
  have peg := v.rate (z := z) h.rank hz.focal
  exact peg

variable [Lander.PrintedKit]

theorem Booked.recovers (h : P.Booked t θ j U d m r)
    (v : P.Scene t θ j D)
    (hz : z.Valid X) (hi : (θ.high j).Wide z.fare)
    {Ω p} (l : Earned P t θ j U m z Ω (convertRank P m z p))
    (b : (Stamp.radio P m z).Domain) :
    ((Stamp.radio P m z).table U).vote b = r.k z.fare (z.batch X) Ω ↔
      Like U (Stamp.neg P m z b) (image P m z p) := by
  obtain ⟨c,swell,e⟩ := hz.swell h.claim.ready.xy
  refine (h.claim.resonates.recover hz hi stamp_meets e (h.good_stamp hz hi v)
    (h.claim.good.earns hi swell) ((stamp_reads_iff (d := d) ..).mpr l) b).trans
    (tendsto_congr' (.of_forall fun i => ?_))
  let s := Stamp.radio P m z i
  have g : s.shot.port.tag ((K).radio z |>.glow p i) = image P m z p i := s.seal_glare _
  dsimp only
  rw [← g]
  exact (s.shot.rdist_tag ..).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay
