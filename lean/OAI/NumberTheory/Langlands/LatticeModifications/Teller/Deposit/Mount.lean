module
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Rail
import OAI.NumberTheory.Langlands.LatticeModifications.Pane

/-! # Mount through a given deposit check -/

public noncomputable section
-- Composite definitional equalities.
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit
open PIT Supply Wall Emission Peak Cleaver _root_.CategoryTheory DG

variable [Serre.Available.{0}]
  {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {R : Roster} {S : Wall.Shape R}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
  {P : Counter S F} {D : Deposit (m.station U F) (x.wide p m) P}
  {b : x.Buttons} {j : ℕ → ℕ} {u : x.Daywheel b j m F}
  {H : F → ℚ}

variable {f : D.berth.feasible}
  {θ : (x.venue U .direct F m).C ⟶ (D.drawer f).C}

theorem Check.slip (k : D.Check f θ) :
    Nonempty (D.Slip f θ) :=
  k.gen

theorem metal_good (D : Deposit (m.station U F) (x.wide p m) P)
    [MintLaw] : D.berth.mint.Good 1 :=
  (Heart.master _).toGood

theorem alloy_good (d : D.Pass) [MintLaw] : (alloy d).Good 1 :=
  D.metal_good.pull_one d.login.scales

namespace Fits

variable [CanvasLaw] (h : D.Fits b j)
include h

theorem license_orth [DepositLaw] (f : D.berth.feasible) :
    (D.berth.till f).home.License F.cone P.dir.old := by
  let : Finite P.ι := h.officeSeen.rich.finite
  exact (Lab.Venue.staffed
    (h.officeSeen.rich.priced D.metal_good.metal.complete).bench).license h.healthy.valid.safe

variable [CastLaw]

theorem paidEye [DepositLaw] : Nonempty D.paidEye :=
  h.officeSeen.correct.shadow D.metal_good

theorem sight [DayLaw] (d : D.Pass) : Nonempty (sight d) :=
  h.wallSeen.valid.sightline .direct (alloy_good d)

end Fits

namespace Quartz

private theorem high [DayLaw] (q : D.Quartz u) (h : D.Fits b j) :
    ((x.stage U).bill F m).studio.High q.wallPen :=
  q.bare.high h.wallSeen.toStocked (by rw [north_plain]; exact F.window_enters)

variable [DepositLaw] [DayLaw] [CanvasLaw]

abbrev iris (q : D.Quartz u) (f : D.berth.feasible) :
    Light (D.drawer f).C (Slide.fuel D.metal) (F.degrees j) :=
  Slide.iris (V := D.paint.bill.studio) (A := D.berth.mint)
    F.cone q.officePen P.dir.old f

variable [CastLaw]

abbrev Mounted (q : D.Quartz u) (h : D.Fits b j)
    (w : D.Slip f θ) {d : D.Pass} (a : sight d) (v : D.paidEye) :=
  Slide.Window (W := D.drawer f) (q.glide d h) w a v
    (Slide.fuel D.metal) (Slide.surge D.metal) (q.iris f)

variable [PackLaw] [Test.RFLaw]

theorem mount (q : D.Quartz u) (h : D.Fits b j)
    (k : D.Check f θ)
    (w : D.Slip f θ) {d : D.Pass} (a : sight d) (v : D.paidEye) :
    Light.Shines (q.iris f) F.cone (north F.plainHead F.rays) (D.drawer f).P.price 1 ∧
      Nonempty (q.Mounted h w a v) :=
  Slide.flash (p := P.dir.old) (a := f) (q.glide d h) w a v
    h.wallSeen.valid (by rw [north_plain]; exact F.window_covers) (q.high h)
    h.officeSeen.rich (h.license_orth f)
    (north_route _ _) D.metal_good d.login.scales k

end Quartz
end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit
