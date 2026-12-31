module

public import OAI.NumberTheory.Langlands.LatticeModifications.Zither.Plans
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Scene
public import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Rates
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate.Caloric
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Width

/-!
# Rates of a station plan

In appointment normalizations used on returning from terrain to the rank
station. Currency units: unary divided by reference volume; dyad by its square.
Face can be the pair itself or a side.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Zither.Plans

set_option autoImplicit false

open Solo Supply ArithmeticIntersections Arith ArithmeticShtukas Permafrost

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  {W : Palace S} (A : Stay W)
  {g : Rise A.l Unit} {t : Terrain A.l (fun _ => g.y ())}
  {θ : Choreo.Tune A.l (g.y ())}
  (p : Plans g t θ)

def rates : Rates g where
  offset := A.offset
  speed := θ.w
  colors := t.colors
  weave := p.harp.B

/-- Computing a subface-supported quantity on that subface gives
the same width as on the pair. -/
lemma reach_pair {G : Face} (h : G ⊆ θ.pair.face) {x : PIT.Qty} (hx : G.supports x) :
    (p.rates A).reach θ.pair.face x = (p.rates A).reach G x :=
  p.harp.spanQty_of_support h hx

/-- Normalized fee of the pair chamber before fan deductions. -/
lemma dial (x : PIT.Qty) :
    A.fee t θ 1 x = (p.rates A).peak ((p.rates A).reach θ.pair.face x) := by
  let q : Harp g t θ := { p.harp with j := 1 }
  change (θ.dial q.j).price t x / A.vol ^ 2 = _
  rw [q.price, show (q.j : ℝ) = 1 from Rat.cast_one, div_eq_mul_inv, ← inv_pow, mul_comm]
  rfl

/-- Normalized dyad royalty at fan. -/
lemma excise (j : p.j = 1) (v : S.FanMap) (x : PIT.Qty) (z : ℚ) (Ω : Anchor.Plaque S) :
    (A.vol ^ 2)⁻¹ * p.harp.xi v x z Ω =
      let r := p.rates A
      let w := r.reach θ.pair.face x
      Anchor.area Ω * (r.peak w - r.debit v.mass w z) := by
  have hj : (p.harp.j : ℝ) = 1 := by rw [show p.harp.j = 1 from j, Rat.cast_one]
  rw [Harp.xi, hj, mul_left_comm, mul_sub, ← inv_pow]
  rfl

private lemma span (G : Face) (x : PIT.Qty) :
    S.clock.span (S.clock.bleed (t.sched.paint G (fun i => x i))) =
      (p.rates A).reach G x := by
  rw [Schedule.paint, S.clock.bleed_tint]
  rfl

/-- Normalized unary fan tariff, as in the Pulp fare rate. -/
lemma drip (G : Face) (v : S.FanMap) (x : PIT.Qty) (z : ℚ) :
    p.pantry.tariff t G v x z / A.vol =
      (p.rates A).drip v.mass ((p.rates A).reach G x) z := by
  have h : g.cloth (t.sched.paint G (fun i => x i)) =
      Rates.arrange g ((p.rates A).reach G x) := by
    funext i
    rw [Rise.cloth_apply, p.span A]
    rfl
  rw [Moray.Pantry.tariff, h, div_eq_mul_inv, mul_comm]
  rfl

lemma volume (G : Face) (x : PIT.Qty) :
    Lander.Plate.volume t G x / A.vol =
      (p.rates A).unary ((p.rates A).reach G x) := by
  rw [Lander.Plate.volume, S.clock.lenRR_real, p.span A,
    S.clock.vol_zero, div_one, div_eq_mul_inv, mul_comm]
  rfl

lemma good [VelocityKit.{0}] {D : Daylight S} {r : Wall.Reservoir} {j : ℚ}
    (h : p.Harmonious D r) (s : A.Scene t θ j D) :
    0 < p.salon.flare.m ∧ (p.rates A).OK p.salon.flare.m := by
  have warp := h.stock.tour.warp
  have dim := warp.1
  rw [two_mul] at dim
  refine ⟨?_, ⟨fun i => s.sky.order.domain.pos.trans (s.sky.speed_lower i),
    dim, warp.2.2.1⟩⟩
  have pos : 0 < S.clock.totalDim := by
    let := s.sky.panels
    exact Finset.sum_pos (fun i _ => s.sky.dim i) Finset.univ_nonempty
  rw [Rise.dim, Fintype.card_unit, mul_one] at dim
  omega

end OAI.NumberTheory.Langlands.LatticeModifications.Zither.Plans
