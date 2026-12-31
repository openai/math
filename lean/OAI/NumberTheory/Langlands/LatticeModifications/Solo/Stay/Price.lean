module

public import OAI.NumberTheory.Langlands.LatticeModifications.StitchingStation
import OAI.NumberTheory.Langlands.WireSys.OpBasic
import OAI.NumberTheory.Langlands.WireSys.Estimates

/-!
# Price of a developed raw cut

At a stationary scene: distances in raw terrain units develop at
the mass divided by squared displacement.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay
open ArithmeticIntersections Arith Supply Emission ArithmeticShtukas Gig Choreo Cuisine Tide

private lemma scalar (aux marker ribbon val : ℝ) (h : marker ≠ 0) :
    aux * marker / (marker / ribbon / val) = val * (ribbon * aux) := by
  rw [div_div_eq_mul_div,div_div_eq_mul_div,mul_assoc aux,mul_assoc aux,mul_assoc marker,
    mul_comm aux,mul_assoc marker,mul_div_cancel_left₀ _ h,mul_assoc]

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S} {P : Solo.Stay W} {a : S.QuakeShape} {t : Terrain P.l fun _ => a}
  {θ : Tune P.l a} {j : ℚ} {I : Type} {U : UFrame I} {D : Daylight S}

variable {d : Deck U} {m : (P.seat.script.theme I).Records}

open Stamp Stereo Almanac Filter _root_.Topology Anchor

local notation "X" => Years.harbor (P.seat.years I) U θ.pair.face m

variable {z : Buoy I W.bg.N.op}

namespace Stamp
omit [Serre.Available]

variable (P t U m z)

abbrev unit (i : I) := t.unit W.bg.gears (word P m z i)

abbrev magnification (i : I) :=
  P.out.sys.op.mass (W.foundry.ribbon.v (word P m z i)) * P.out.sys.op.mass (z.aux i)

abbrev priced (c : ℝ) :=
  Tendsto (fun i => unit P t m z i * magnification P m z i) U.f (𝓝 c)

abbrev bill (p q : DomainLog P m z) (i : I) :=
  dist (p ⟨i,()⟩) (q ⟨i,()⟩) / unit P t m z i

variable {P t U m z} {c : ℝ} {p q : DomainLog P m z}

omit [VelocityKit] in
lemma cost (p q : DomainLog P m z) (i : I) :
    dist (develop P m z p i) (develop P m z q i) =
    bill P t m z p q i * (unit P t m z i * magnification P m z i) := by
  rw [bill, ← mul_assoc, div_mul_cancel₀ _ (Terrain.unit_pos ..).ne']
  erw [WireSys.dist_cyl,WireSys.dist_cyl,WireSys.dist_toOp,mul_assoc]
  rfl

variable {Ω : Plaque S}

local notation "Mine" => Earned P t θ j U m z Ω

lemma priced.forward (h : priced P t U m z c) (hp : Mine p) (hq : Mine q) :
    Like U (develop P m z p) (develop P m z q) := by
  have b : Tendsto (bill P t m z p q) U.f (𝓝 0) := (Tariff.Tracks.eq_iff hp hq).mp rfl
  have g := b.mul h
  rw [zero_mul] at g
  exact g.congr fun i => (cost p q i).symm

lemma priced.backward (h : priced P t U m z c) (pos : 0 < c) (hp : Mine p)
    (e : Like U (develop P m z p) (develop P m z q)) :
    Mine q := by
  have b : Tendsto (bill P t m z p q) U.f (𝓝 0) := by
    have g := Tendsto.div e h pos.ne'
    rw [zero_div] at g
    refine g.congr' ((Tendsto.eventually h (lt_mem_nhds pos)).mono fun i hi => ?_)
    dsimp only [Pi.div_apply]
    rw [cost (t := t), mul_div_cancel_right₀ _ hi.ne']
  exact (Tariff.tracks_of_tendsto_iff (L := pure ()) (fun _ => hp) tendsto_const_nhds).mpr
    fun _ a => .of_forall fun _ => b.eventually (ge_mem_nhds a)

end Stamp

variable [SprintKit]

local notation "K" => Gig.Seat.series (P.role d m) θ.pair

omit [Serre.Available] in
/-- Price of any slot or subface. The earned-mass hypothesis just uses the sticker
and the career data (it doesn't depend on the particular career face). -/
lemma Scene.face_price (v : P.Scene t θ j D) (rank : (P.pulp t).RankDeck θ.pair.face d m)
    (ready : W.foundry.Ready) (key : P.seat.tailor.Key W.shop)
    {f : Face} (sub : f ⊆ P.face) (hf : z.toSticker.Focal (m.station U f))
    {c} (mass : (K).EarnsMass z c) :
    priced P t U m z (c / P.vol ^ f.slots.card) := by
  refine (mass.div (v.face_rate (z := z) rank sub hf)
    (pow_pos (P.pulp t).vol_pos _).ne').congr fun i => ?_
  have e (u : W.bg.N.op) : P.out.sys.op.mass u = W.foundry.rank u :=
    (P.turn.op.mass_eq u).symm.trans ((P.seat.dress.direct.base.mass_eq u).trans
      ((Stamp.radio P m z i).shot.mass key.shiny.toStaffed _))
  have u : 0 < (K).st.unit z.mark i := ((K).st.s i).unit_pos ..
  have ee : ((K).years i).rank (z.aux i) = W.foundry.rank (z.aux i) := key.shiny.rank _
  rw [Pi.div_apply, Career.stipend, ee, scalar _ _ _ _ u.ne',
    magnification, e, e, ← ready.calibration]
  rfl

omit [Serre.Available] in
lemma Scene.price (v : P.Scene t θ j D) (rank : (P.pulp t).RankDeck θ.pair.face d m)
    (ready : W.foundry.Ready) (key : P.seat.tailor.Key W.shop)
    (hf : z.toSticker.Focal (K).st) {c} (mass : (K).EarnsMass z c) :
    priced P t U m z (c/P.vol^2) := by
  have card : θ.pair.face.slots.card = 2 :=
    (congrArg Finset.card v.sky.pair.slots).trans (Finset.card_pair v.sky.pair.ne)
  rw [← card]
  exact v.face_price rank ready key rank.sub hf mass

lemma Booked.price {r : (P.role d m).sheets}
    (h : P.Booked t θ j U d m r) (v : P.Scene t θ j D)
    (hz : z.Valid X) {c} (mass : (K).EarnsMass z c) :
    priced P t U m z (c/P.vol^2) :=
  v.price h.rank h.claim.resonates.runs.ready h.claim.resonates.runs.keyed.exists.choose_spec
    hz.focal mass

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay
