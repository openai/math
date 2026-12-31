module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ribbon.Spectrum
public import OAI.NumberTheory.Langlands.LatticeModifications.Ribbon.School
public import OAI.NumberTheory.Langlands.LatticeModifications.Ribbon.Palette
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Cab.Pod

/-!
# Pricing the staff

Internal junction. The room's job is Staff.z. Record what we need
on a jubilee booth, with the two single-engine booths acting
definitionally through the fixed tracks.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ribbon

open Peak PIT Wall Supply Mandate Filter Sleeve
open LongBridge Clerk Rees

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {P : Site l y}
    {I : Type} {M : Machine I}
    (j : Jubilee P) (r : Cab M P) (a : Staff M)

abbrev port : Pod j.T.path.air.shape M := r.pod j.H false j.X a.x j.L.hx
abbrev bow : Pod j.T.path.air.shape M := r.pod j.H true j.Y a.y j.L.hy
abbrev pair : Duo (port j r a) (bow j r a) (j.arena r a.z) :=
  ⟨j.saddle,j.L.C⟩

variable [Serre.Available.{0}]

abbrev Flight := Booth (Worth.Mask S) (dial (j.Q r)) (port j r a) (bow j r a)

abbrev rig (b : Bool) : j.H.D.Rig := if b then j.Y else j.X

abbrev turn (b : Bool) :
    (j.H.counter b (rig j b)).Yaw → (Seat.arm (port j r a) (bow j r a) b).P.Yaw :=
  match b with
  | false => id
  | true => id

abbrev card (b : Bool) :
    j.e.P.O.Prices (Seat.arm (port j r a) (bow j r a) b).P :=
  match b with
  | false => j.H.price false j.X
  | true => j.H.price true j.Y


structure Schedule (B : Flight j r a) : Prop where
  bank : ∃ paint, Bank (j.Q r) paint
  stable : (j.Q r).Stable
  money : Wealth M
  route : j.Route
  card (b) : (card j r a b).Good
  valid : (B.bourse j.Ω).Valid (pair j r a)
    (lease (j.envelope r a.z)) (j.envelope r a.z).reader
  live {h} (pos : 0 < h) {z} (hz : Bracket.Open (pair j r a) h z) (i : Rees.Window h) :
    (j.arena r a.z).head.Live (Bracket.tag (pair j r a) z i)
  ready {h} (pos : 0 < h) {z} (hz : Bracket.Open (pair j r a) h z) :
    Ready r.wheel.U (B.chest z).vault z.box
  dispatch {h} (pos : 0 < h) (b X Y yaw q) :
    let z := (Seat.pose (port j r a) (bow j r a) b X Y yaw).bracket q
    let f := toll (Ribbon.card j r a b) yaw
    Bracket.Open (pair j r a) h z →
      j.e.P.O.Valid f ∧ (B.chest z).vault = (chest (j.Q r) b f (X+Y) q).vault
  pays : (scene j r a.z).Pays (j.envelope r a.z) (Worth.mass j.Ω j.Ω)

variable {j r a} {B : Flight j r a} (good : Schedule j r a B)

include good

theorem staff_swept [Custodian.PrintingKit] (b : Bool) {h} (pos : 0 < h) :
    Swept (B.bourse j.Ω) (pair j r a) b (toll (card j r a b)) (j.Q r).W h := by
  obtain ⟨paint,bank⟩ := good.bank
  exact swept (Q := j.Q r) (v := j.arena r a.z) rfl bank good.stable good.money
    B (pair j r a) b h (toll (card j r a b)) (fun _ => good.ready pos)
    (good.dispatch pos b)

open AG _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab
section

variable {m : Brocade j.T.path.air.shape} {b : Bool}
    {ray : ℚ → (j.H.counter b (rig j b)).Yaw}
    (blanket : Blanket j.σ m)
    (zero : ∀ x i, m.discharge j.T.path.fan x 0 i = 0)
    {c : m.Seal j.H.D.A.D} {n : ℕ+} {U : Set j.H.D.A.D.Stone}
    (trade : m.Trade j.H.D.A c n) (clopen : IsClopen U)

include blanket zero trade clopen

private theorem staff_yield {e} (price : m.Prices c n U (rig j b) e)
    (cost : ∀ z, (j.H.counter b (rig j b)).costs.cost (qr (ray z)) = (z : ℝ) • e)
    {d : ℚ} (pos : 0 < d) :
    Hue (card j r a b) (turn j r a b ∘ ray) n ∧
    Duty _ (lease (j.envelope r a.z)) (j.envelope r a.z).reader
      ((scene j r a.z).earn (Worth.mass j.Ω j.Ω) m U)
      (fun z => enter (pair j r a) b (turn j r a b (ray z)))
      (enter (pair j r a) b (beat _ (d * (n:ℕ)))) d := by
  cases b
  · exact good.pays.pair blanket zero (j.crate false j.X) j.u good.route.ventures_x.ramp
      price clopen trade (good.card false) cost pos.le
  · exact good.pays.pair blanket zero (j.crate true j.Y) j.v good.route.ventures_y.ramp
      price clopen trade (good.card true) cost pos.le

theorem staff_rail [Custodian.PrintingKit]
    {e} (price : m.Prices c n U (rig j b) e)
    (cost : ∀ z, (j.H.counter b (rig j b)).costs.cost (qr (ray z)) = (z : ℝ) • e)
    {d : ℚ} (pos : 0 < d)
    (reserve : r.W ≤ (d : ℝ) * (n:ℕ) * j.H.D.stamp.depth)
    {h : ℚ} (hh : 0 < h) :
    Rail (B.bourse j.Ω) (pair j r a) (lease (j.envelope r a.z)) h d b
      (turn j r a b ∘ ray) (fun X Y z =>
        let u := reach P P.X X + reach P P.Y Y
        Worth.mass j.Ω j.Ω * (gross P.s h u - loss j.T.path.air m (leg j.T.path U) h u z)) := by
  obtain ⟨hue,pay⟩ := staff_yield good blanket zero trade clopen price cost pos
  refine rail good.valid hh (good.live hh) pos ?_ hue
    (staff_swept good b hh) pay _ ?_
  · cases b <;> exact reserve
  · intro X Y hx hy
    funext z
    exact (scene j r a.z).earn_join P m U (fun _ => rfl) P.left P.right hx hy _ _ _

end
end OAI.NumberTheory.Langlands.LatticeModifications.Ribbon
