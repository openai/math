module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.RampYear

/-!
# The calendar at a picked family of masks

Low part: outer leaves of peak pricing, one per outer date. Before
specifying the masks themselves we can work just with areas and bills.
This schedules a *year* with one entry per outer date × inner year.
The plate of a given bill comes from its wheel tags; economically the
main change is that the unit and the candle account for the area.

Applications usually work with the leaf schedule assembled elsewhere
from a frame + picker. No validity assertions here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Filter PIT Supply Custodian Peak
open scoped Ac _root_.Topology
open Pillar (Annual)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p}
variable {s : Spire l} {Ω : Set (Offset S.n F)} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}
variable {R : Turret} {u : e.O.Sale}

/-- Year station, with padding in ordinary width tests. -/
abbrev wide (R : Turret) (r : PIT.Station I) : PIT.Station (R.Year I) :=
  { R.station r with pad := 1 }

abbrev wideLamps (R : Turret) (L : Lamps M) : Lamps (R.machine M) :=
  fun y => L y.2

abbrev wideHolders (R : Turret) (h : Holders L) : Holders (wideLamps R L) :=
  fun y => h y.2

structure Leaf (r : PIT.Station I) (e : Eagle s Ω) (R : Turret) where
  paint : ((r.F → ℝ) × ℝ) →ₗ[ℝ] S.clock.PeakWidth
  area (t : R.T) : ℝ
  pos (t) : 0 < area t
  bill (t : R.T) (j : ℚ) (a : e.O.Fee) : s.Pair → ℝ

namespace Leaf
variable (w : Leaf r e R)

/-- Fees only depend on the outer date, not the inner year. -/
def fee (j : R.Aperture) (a : e.O.Fee) (t : R.T) : s.Pair → ℝ :=
  w.bill t (Drift.seq j t) a

def shape : ((r.F → ℝ) × R.Aperture) →+ S.clock.PeakWidth :=
  w.paint.toAddMonoidHom.comp
    ((AddMonoidHom.fst ..).prod ((Drift.limitHom R.U).comp (AddMonoidHom.snd ..)))

def candle (L : Lamps M) (y : R.Year I) : ℝ := (L y.2).factor / w.area y.1

lemma candle_pos (L : Lamps M) (y : R.Year I) : 0 < w.candle L y :=
  div_pos (L _).pos (w.pos ..)

def lamp (L : Lamps M) : Lamps (R.machine M) :=
  torches (wideLamps R L) (w.candle L) (w.candle_pos L)

variable (Q : Floor r h e)

def panel (j : R.Aperture) (a : e.O.Fee) : (wideHolders R h).Panel :=
  fun y => Q.tag (w.fee j a y.1) y.2

def coin (A : R.Year I → Tokens) : Pillar.Cash (R.frame r.U) where
  unit y := (Q.Z.page (A y).pay y.2).stall.width *
    (Q.Z.page (A y).pay y.2).stall.unit * w.area y.1
  pos := .of_forall fun y => mul_pos
    (mul_pos (Q.Z.page (A y).pay y.2).stall.width_pos
      (Q.Z.page (A y).pay y.2).stall.unit_pos) (w.pos ..)

variable (u : e.O.Sale)

/-- Economic data for a sale. -/
def calendar :
    Calendar (wide R r) (wideHolders R h) u.reprice R.Aperture s.Pair (R.Year I) I where
  shape := w.shape
  active j := 0 < Drift.limitHom _ j
  panel := w.panel Q
  W := Q.W
  lit y := Q.lit y.2
  candle := w.candle L
  pos := w.candle_pos L
  u := R.frame r.U
  v y := Q.year y.2
  when_ y := Prod.mk y.1
  area y := w.area y.1
  fee j a y := w.fee j a y.1
  books _ := Q.b
  wallet y := Q.wallet y.2
  tag A y := (A y).pay
  coin := w.coin Q

abbrev annual : Annual (wide R r) (w.lamp L) u.reprice R.Aperture :=
  (w.calendar Q u).annual

end Leaf

end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
