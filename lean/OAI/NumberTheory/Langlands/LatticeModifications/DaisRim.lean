module

public import OAI.NumberTheory.Langlands.LatticeModifications.DaisAssay
public import OAI.NumberTheory.Langlands.LatticeModifications.Revenue
public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Sage
public import OAI.NumberTheory.Langlands.LatticeModifications.Cirro.Gust
import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Theatre.Horoscope
import OAI.NumberTheory.Langlands.LatticeModifications.KH.Stay

/-!
# Clearance by the Raw test

Interfaces for saturation measurements at the given horizontal system.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

set_option autoImplicit false

open ArithmeticIntersections Arith Supply Solo Wall Moray Filter Inspector KH PIT
open scoped _root_.Topology

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
  {W : Palace S}
  [Serre.Available.{0}] {D : Daylight S} {r : Reservoir} {c : Census}
  {I : Type} {U : UFrame I} {f : Face} {j : ℕ}
  {K : Set S.clock.Color} {v : S.FanMap}

namespace Inspector

/-- At ordinary actual bookings the saturation fits under the booked plan,
up to negligible error. Thus e.g. useful when measuring after a cut. -/
theorem Sage.wage_below (h : Sage W D r c) (d : Donor W)
    {g : Rise d.l Unit} {Q : Pantry g} {z} {t : Terrain d.l z}
    (gate : Q.Gate r K t f j) {u} {deck : Deck U} {m e}
    (watch : Watch (h.port d).warrant t f u deck m e)
    {x A n} (tier : Tier deck f 5 x A n)
    {a b} (aok : a ∈ Set.Ioo 0 (Q.rate D K))
    (live : XP.Live f a x b) (pos : 0 < b)
    {y} (sat : StampSat (o := d.out) deck t j (Q.district D v) b (glyph deck A) y) :
    AtOrBelow (o := d.out) deck t (glyph deck A) y
      (fun i => (m i).plan (glyph deck A i)) := by
  obtain ⟨op, clear⟩ := gate.serve (h.frond d).fuel v
  let T : Theatre (h.port d).warrant U z := ⟨t, u, f, j, deck, m, 1⟩
  have play : T.Play := ⟨watch.toBerth, .of_forall fun _ => le_rfl, watch.ok⟩
  have spring := (h.vernal d _).approve (h.frond d).fuel play clear
  have sat' := spring.receipts.saturated (tier.drop (by decide)) (live.larger aok.2.le) pos
  have below := sat.least _ sat'.upper
  have fits := spring.toSeasoned.zodiac (Theatre.Literal.here T) (o := op)
    (spring.shown aok live) tier
  erw [AtOrBelow]
  have sum := Tendsto.add below fits
  rw [add_zero] at sum
  refine squeeze_zero (fun _ => div_nonneg (gap_nonneg ..) (Terrain.unit_pos ..).le)
    ?_ sum
  intro i
  rw [← add_div]
  exact div_le_div_of_nonneg_right (gap_triangle ..) (Terrain.unit_pos ..).le

end Inspector

namespace Dais

/-- Sparse probes at varying offsets.
Specifically: suppose we have a base plaque `v` and
want to use it translated by offset `a`.
What if one can test only on *some*
translates for each chosen width/order?
Even if the offsets available vary with the test
(and don't include `a` itself),
the following will suffice. -/
def Roving (P : Pulp W) (D : Daylight S) {g : Rise P.l Unit} (Q : Pantry g)
    (K : Set S.clock.Color) (f : Face) (j : ℕ) (v : S.FanMap)
    (a : Offset S.n k) : Prop :=
  ∀ ε : ℝ, 0 < ε → Anther.Cofinal f (Q.rate D K) fun x b =>
    ∃ᶠ a' in 𝓝 a, ∃ v', v.ShiftsTo v' a' ∧ Probe P D Q f j v' ε x b

structure Rim (W : Palace S) (D : Daylight S) (r : Reservoir) (c : Census) : Prop where
  revenue : Revenue W D r
  sage : Sage W D r c
  wake (d : Donor W) : Cirro.Wake d.out d.l D r

namespace Rim

variable (h : Rim W D r c)
include h

section Slot

variable {P : Pulp W} {g : Rise P.l Unit} {Q : Pantry g}

theorem escrow_raw (gate : Q.Gate r K P.t f j)
    (p : Raw P D Q K f j v) :
    P.Escrow D Q K f j v :=
  (h.sage.frond P.toDonor).escrow_raw gate p

theorem raw (clr : P.Clears D r Q K f j v) :
    Raw P D Q K f j v :=
  (h.sage.frond P.toDonor).raw clr

theorem clears_raw (viable : P.Viable) (sub : f ⊆ P.face)
    (attained : P.seat.sys.Attained) (gate : Q.Gate r K P.t f j)
    (pledged : P.Pledged D Q K f j v)
    (p : Raw P D Q K f j v) :
    P.Clears D r Q K f j v :=
  h.revenue.clears viable sub attained gate pledged (h.escrow_raw gate p)

theorem escrow_roving (gate : Q.Gate r K P.t f j)
    {w : S.FanMap} {a : Offset S.n k} (shift : v.ShiftsTo w a)
    (p : Roving P D Q K f j v a) :
    P.Escrow D Q K f j w := by
  refine (h.wake P.toDonor).fragrant ?_ gate shift
  intro ε ep l u hp lt n
  obtain ⟨_, _, high, lo, hi, live, often⟩ := p _ (half_pos ep) l u hp lt n
  refine ⟨_, _, high, lo, hi, live, often.mono ?_⟩
  rintro _ ⟨v', mov, probe⟩
  exact ⟨_, mov, (h.sage.frond P.toDonor).sniff gate live
    (hp.trans_lt lo) (half_lt_self ep) probe⟩

end Slot

end Rim
end Dais

variable [Reamp.{0}]

abbrev Plaza.Station.Raw (H : Plaza.Station W U) (D : Daylight S) (b : Bool) (v : S.FanMap) :=
  Dais.Raw H.p D H.salon.pantry H.K (H.till b) (H.tillNo b) v

theorem Dais.Rim.iff_raw (h : Dais.Rim W D r c) {H : Plaza.Station W U}
    (site : H.Site D r) {b : Bool} (pledged : H.Pledged D b v) :
    (∃ o, H.Clear D r b ⟨v, o⟩) ↔ H.Raw D b v :=
  ⟨h.raw (P := H.p) (Q := H.salon.pantry) (K := H.K) (f := H.till b) (j := H.tillNo b) (v := v),
    h.clears_raw site.viable (site.till_sub _) site.attained (site.till_gate _) pledged⟩

abbrev Plaza.Station.Roving (H : Plaza.Station W U) (D : Daylight S) (b : Bool)
    (v : S.FanMap) (a : Offset S.n k) :=
  Dais.Roving H.p D H.salon.pantry H.K (H.till b) (H.tillNo b) v a

theorem Dais.Rim.buys_roving (h : Dais.Rim W D r c) {H : Plaza.Station W U}
    (site : H.Site D r) {b : Bool} {w : S.FanMap} {a : Offset S.n k}
    (shift : v.ShiftsTo w a) (pledged : H.Pledged D b w)
    (p : H.Roving D b v a) :
    ∃ o, H.Clear D r b ⟨w, o⟩ :=
  h.revenue.buys site pledged (h.escrow_roving (site.till_gate _) shift p)

end OAI.NumberTheory.Langlands.LatticeModifications
