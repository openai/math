module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Pile
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Overlay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.UnitSlope
public import OAI.NumberTheory.Langlands.RayDefs
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.NumberTheory.Langlands.BTMetric
import OAI.NumberTheory.Langlands.PrismGeo
import OAI.Probability.Langlands.CallConvolution

/-!
# The kinetic pressure bound
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure

open ArithmeticIntersections.Mixed Annuli BLine _root_.MeasureTheory Set
open scoped Classical

/-- A wave tested against a market. `u` is the unit of horizontal rank,
`σ` of height, `L` is available length. Depth basis `σ*L`. -/
structure Wave (a : Arena) (K : Type) [NontriviallyNormedField K] where
  u : ℝ
  σ : ℝ
  L : ℝ
  m : Market K
  act : K → ℝ → a.X
  beam : ℕ → K → a.Y

variable {a : Arena} {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

namespace Wave

open ArithmeticGeometry.Langlands Geometry.Langlands Probability.Langlands

variable (w : Wave a K)

/-- Depth for requested rate. -/
def t (r : ℝ) : ℝ := (w.σ * w.L) * r

def front (z : K) (r : ℝ) : a.X := BT.shift (w.act z (w.t r)) (-w.t r)

def bias (α : ℝ) (j : ℕ) : ℝ := w.σ * (w.m.price j * α)

def point (α : ℝ) (j : ℕ) (i : K × ℝ) : a.Z :=
  a.P.mul (BT.shift (w.front i.1 i.2) (w.bias α j)) (w.beam j i.1)

def cost (α : ℝ) (j : ℕ) (s : Finset (K × ℝ)) : ℝ :=
  rk (pile 0 s (w.point α j)) / (w.u*w.σ)


/-- Leftover rank. -/
def spare : ℝ := BT.mass a.X - w.u*w.L

structure Active (p : ℕ) (h : ℝ) : Prop where
  positive : 0 < w.u
  scale : 0 < w.σ
  width : 0 < w.L
  tolerance : 0 < h
  spare : 0 ≤ w.spare
  small : w.spare ≤ h * w.u
  ray z : pt z ∈ w.m.dom → IsGeoRay (w.act z)
  zero z : pt z ∈ w.m.dom → w.act z 0 = 0
  velocity z : pt z ∈ w.m.dom →
    displacement 0 (w.act z 1) = unitSlope w.spare (w.u*w.L) 0
  poles y : pt y ∈ w.m.dom →
    ∃ q : Poles K, (∀ i, Deep p (y - q.center i) 1) ∧
      ∀ z, pt z ∈ w.m.dom → (∀ i, z ≠ q.center i) →
      ∀ r : ℝ, r ∈ rates h → (∃ d : ℚ, r = d) → q.potential p z = r →
        w.act z (w.t r) = w.act y (w.t r)

structure Passive : Prop where
  rank j z : j ≤ w.m.top → pt z ∈ w.m.dom → rk (w.beam j z) = 0
  norm j z : j ≤ w.m.top → pt z ∈ w.m.dom →
    dist (w.beam j z) 0 ^ 2 = w.σ^2 * w.m.normSq j z
  step j z : j < w.m.top → pt z ∈ w.m.dom →
    dist (w.beam j z) (w.beam (j+1) z) ^ 2 = w.σ^2 * w.m.step j z
  same j z y : j ≤ w.m.top → pt z ∈ w.m.dom → pt y ∈ w.m.dom →
    w.m.same j z y → w.beam j z = w.beam j y

/-- The relevant joint Jensen tests. -/
def Analytic (h : ℝ) : Prop :=
  ∀ α j, j ≤ w.m.top → ∀ x ∈ w.m.dom, ∀ {I : Type} (s : Finset I)
    (z : I → K → K) (r : I → K → ℝ),
    (∀ i ∈ s, z i = id ∨ ∃ y, pt y ∈ w.m.dom ∧ z i = fun _ ↦ y) →
    (∀ i ∈ s, HarmAt x (r i)) →
    (∀ i ∈ s, ∀ᶠ y in x.cn, r i y ∈ rates h) →
    WPSHAt x (fun y ↦ w.cost α j (orders s (fun i ↦ z i y) (fun i ↦ r i y)))

variable {w}

omit [IsUltrametricDist K] in
private theorem kinetic {b m t : ℝ} (hb : 0 < b) (hm : 0 ≤ m) (ht : 0 < t)
    {x x' : a.X} (h : displacement x x' = (unitSlope m b 0).map (t * ·))
    (y y' : a.Y) :
    gap (a.P.mul x' y') (BT.shift (a.P.mul x y) t) ≤
      b/(2*t) * dist y y'^2 + t/(2*b) * m^2 := by
  have hi : Integrable (fun z => b/(2*t) * z^2) (displacement y y') :=
    (memLp_displacement ..).integrable_sq.const_mul _
  have hk := integrable_callPayoff_sub (integrable_displacement x x')
    (integrable_displacement y y') t
  rw [← callPayoff_displacement, a.convolves,
    callPayoff_conv (integrable_displacement ..) (integrable_displacement ..)]
  have ec : (∫ _, t/(2*b) * m^2 ∂(displacement y y')) = t/(2*b) * m^2 := by
    simp [a.mass]
  rw [dist_eq_d₂, ← integral_sq_displacement, ← integral_const_mul,
    ← ec, ← integral_add hi (integrable_const _)]
  apply integral_mono hk (hi.add (integrable_const _))
  intro z
  dsimp only
  rw [h]
  exact unitSlope_call_le hm hb ht _

variable [BT.AptAPI.{0}] {p : ℕ} {h : ℝ}

theorem Active.jump (hw : w.Active p h) {r r' : ℝ}
    (hr : 0 ≤ r) (hd : 0 < r'-r) (hd' : r'-r ≤ h⁻¹)
    {z : K} (hz : pt z ∈ w.m.dom) (y y' : a.Y) (b b' v : ℝ)
    (he : rk y = rk y') (hv : dist y y'^2 = w.σ^2 * v) :
    gap (a.P.mul (BT.shift (w.front z r') (w.σ*b')) y')
        (a.P.mul (BT.shift (w.front z r) (w.σ*b)) y) / (w.u*w.σ) ≤
      ((b'-b)^2 + v)/(2*(r'-r)) + h := by
  have hu := hw.positive
  have hs := hw.scale
  have hl := hw.width
  have hp := hw.tolerance
  have ht : 0 < w.t r' - w.t r := by
    rw [t,t,← mul_sub]; positivity
  have ht0 : 0 ≤ w.t r := by rw [t]; positivity
  have hdsp := (hw.ray z hz).displacement_between ht0 (ht0.trans (sub_pos.mp ht).le)
  rw [hw.zero z hz, hw.velocity z hz] at hdsp
  have hi := kinetic (by positivity) hw.spare ht hdsp (BT.shift y (w.σ*b)) (BT.shift y' (w.σ*b'))
  have hv' : dist (BT.shift y (w.σ*b)) (BT.shift y' (w.σ*b')) ^ 2 =
      w.σ^2 * ((b'-b)^2 + v) := by
    rw [BTMetric.dist_shift_left_sq, BTMetric.dist_shift_right_sq, hv, rk_shift, he, a.mass]
    ring
  rw [hv', a.P.mul_shift, a.P.mul_shift] at hi
  apply (div_le_iff₀ (mul_pos hu hs)).mpr
  have e (r b) (y : a.Y) :
      a.P.mul (BT.shift (w.front z r) b) y = BT.shift (BT.shift (a.P.mul (w.act z (w.t r)) y) b) (-w.t r) := by
    rw [front, a.P.shift_mul, a.P.shift_mul, shift_shift, shift_shift, add_comm]
  rw [e, e, gap_shift_left, neg_neg, shift_shift _ (-w.t r), neg_add_eq_sub]
  refine hi.trans ?_
  have te : w.t r' - w.t r = w.σ*w.L*(r'-r) := (mul_sub ..).symm
  rw [add_mul (_/_) h]
  apply add_le_add
  · rw [te]
    apply le_of_eq
    field_simp
  · rw [te]
    calc
      _ ≤ w.σ*w.L*h⁻¹ / (2*(w.u*w.L)) * (h*w.u)^2 := by
        have := hw.spare
        gcongr
        exact hw.small
      _ = (h * (w.u*w.σ)) / 2 := by field_simp
      _ ≤ _ := half_le_self (by positivity)

theorem pressure (ha : w.Active p h) (hb : w.Passive) (hc : w.Analytic h) (α : ℝ) :
    Annuli.Pressure p w.m h α (w.cost α) where
  empty j _ := by rw [cost, pile_empty, a.zeroZ, zero_div]
  single j hj S _ z r hm := by
    obtain ⟨hz,hr,hr'⟩ := hm
    have e := ha.jump (le_refl 0) (r' := r) (by simpa using ha.tolerance.trans_le hr)
      (by simpa using hr') (z := z) hz 0 (w.beam j z) 0 (w.m.price j * α) _
      (by rw [a.zeroY, hb.rank j z hj hz]) (by rw [dist_comm]; exact hb.norm j z hj hz)
    have hzero : w.front z 0 = 0 := by simp [front,t,ha.zero z hz]
    rw [hzero, mul_zero, shift_zero, a.origin, sub_zero, sub_zero] at e
    refine le_trans ?_ e
    rw [cost, cost, ← sub_div, pile_insert, ← gap_eq]
    exact div_le_div_of_nonneg_right (gap_anti_right (pile_base ..) _)
      (mul_nonneg ha.positive.le ha.scale.le)
  discount j hj I s z r r' hr hr' hd := by
    rw [cost, cost, ← sub_div, orders, orders, pile_image, pile_image]
    refine (div_le_div_of_nonneg_right (pile_sub_le ..)
      (mul_nonneg ha.positive.le ha.scale.le)).trans ?_
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨hz,_,hr⟩ := hr i hi
    have hr' : 0 ≤ r' i := ha.tolerance.le.trans (hr' i hi).2.1
    rw [Market.delta, sub_mul]
    exact ha.jump hr' (ha.tolerance.trans_le (hd i hi)) ((sub_le_self _ hr').trans hr)
      hz _ _ _ _ _ ((hb.rank _ _ hj.le hz).trans (hb.rank _ _ hj hz).symm)
      (hb.step _ _ hj hz)
  merge j hj y hy := by
    obtain ⟨q,hq,him⟩ := ha.poles y hy
    refine ⟨q,hq,?_⟩
    intro z hz hzc hs r hr hrat hrp S _ hS
    have e : w.point α j (z,r) = w.point α j (y,r) := by
      dsimp only [point,front]
      rw [him z hz hzc r hr hrat hrp, hb.same _ _ _ hj hz hy hs]
    rw [cost, cost, pile_insert, e, sup_eq_right.mpr (pile_entry _ _ hS)]
  subharmonic := hc α

end Wave


/-- A ticket equipped with an active wave. Fields organized purely for
the price estimate; raw, block fronts etc are used elsewhere. -/
structure Kiosk (a : Arena) (K : Type) [NontriviallyNormedField K] (I H : Type) where
  t : Ticket K I H
  put : H → a.Y
  act : K → ℝ → a.X
  u : ℝ
  σ : ℝ
  L : ℝ
  z : I → K
  δ : ℝ

namespace Kiosk

variable {I H : Type} (k : Kiosk a K I H)

def wave : Wave a K where
  u := k.u
  σ := k.σ
  L := k.L
  m := k.t.market
  act := k.act
  beam j z := k.put (k.t.passive j z)

def surge [Zero H] : Surge a I where
  l := k.t.price
  v := k.t.gram.yy.toNNReal
  beam i := k.put (k.t.plate i 0 0 (k.t.price * k.σ))
  front i := k.wave.front (k.z i) (k.t.price - k.δ)

variable [Zero H] [MetricSpace H] [Fintype I]

structure Good (p : ℕ) (h T : ℝ) (raw : I → ℝ → H) (C η D : ℝ) : Prop where
  ticket : k.t.Valid p h T k.z (fun _ => k.δ) k.σ raw C η D
  active : k.wave.Active p h
  analytic : k.wave.Analytic h
  iso : Isometry k.put
  zero : k.put 0 = 0
  rank v : rk (k.put v) = 0

variable {k} {p : ℕ} {h T C η D : ℝ} {raw : I → ℝ → H}
variable (g : k.Good p h T raw C η D)
include g

theorem Good.passive : k.wave.Passive where
  rank _ _ _ _ := g.rank _
  norm j z hj hz := by
    rw [← g.zero]
    change dist (k.put _) _ ^ _ = _
    rw [g.iso.dist_eq]
    exact g.ticket.norm j hj z hz
  step j z hj hz := (congrArg (·^2) (g.iso.dist_eq ..)).trans (g.ticket.step j hj z hz)
  same j z y hj hz hy h := congrArg k.put (g.ticket.same j hj z y hz hy h)

theorem Good.yy [Nonempty I] : 0 ≤ k.t.gram.yy := by
  let i := Classical.arbitrary I
  have hv := g.ticket.metric i 0 0 1 0 0 0 zero_le_one le_rfl
  simpa [Gram.eval] using (sq_nonneg _).trans_eq hv

theorem Good.quotes [Nonempty I] [CAT0 H] [BT.AptAPI.{0}] :
    k.surge.Quotes (Fintype.card I) (k.u*k.σ) k.σ T D := by
  intro α hα
  let x i := BT.shift (k.surge.front i) (k.σ * (k.t.price * α))
  let y := k.put ∘ k.t.finish k.σ
  let z := k.put ∘ k.t.start k.z
  have h0 : a.P.mul 0 (y none) = 0 := by
    change a.P.mul 0 (k.put 0) = _
    rw [g.zero, a.origin]
  have h0' : a.P.mul 0 (z none) = 0 := h0
  refine ⟨Arena.pipe x y, h0.ge.trans (pile_base ..), fun i => ?_, ?_⟩
  · rw [Surge.point, mul_assoc]
    exact pile_entry _ (fun i => a.P.mul (x i) (y (some i))) (Finset.mem_univ i)
  obtain ⟨b,hb,hb'⟩ := g.ticket.grading
  have c : Arena.gauge x y ≤ Arena.gauge x z :=
    (Arena.gauge_grade x g.iso hb').trans (Arena.gauge_grade x g.iso hb)
  rw [Arena.gauge, Arena.gauge, h0, h0', sub_le_sub_iff_right] at c
  have hraw := g.ticket.upper α hα _ (Wave.pressure g.active g.passive g.analytic α)
  rw [Wave.cost, orders, pile_image] at hraw
  refine c.trans ?_
  rw [Arena.pipe, h0', mul_assoc, mul_comm (k.u*k.σ), ← mul_assoc,
    show (k.surge.v:ℝ) = k.t.gram.yy from Real.coe_toNNReal _ g.yy]
  exact (div_le_iff₀ (mul_pos g.active.positive g.active.scale)).mp hraw

end Kiosk
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
