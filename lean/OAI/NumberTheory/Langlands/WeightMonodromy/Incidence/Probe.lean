module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Fire
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Detail
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Exploring at a distance

Auxiliary probes on low vertices. This is an off-atlas construction:
use a second scale to test the vertices with a full period high side
far below the main region of interest. Deep in that direction there
is plenty of room in RR and the Weather.

This file works at the second scale. We pay a trim δ (much larger
than tolerance at this scale; the price is in terms of the first scale).
Low vertex probes have
* exact throughput cap (each ≤ nominal mass, even by placewise counting);
* joint rank close to volume;
* depths bounded in terms of first-scale quantities.

Probe depths are tailored to the *given mesh* on low, using all places
that can help the high period. (No forward incidence is needed.)
To see the probes detect: their rays supply propagation on high
(use a finer mesh there), and core detection is exact on the high period.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Restr Real Finset

variable {V A G L ι κ : Type} [Fintype V] [Fintype A]
variable {C : Ac} [Abel C] [Measured C]
variable (D : Diagram C V A G) (W : World V A G) (lab : G → L)
variable (P : Route V L) (anchor : V) (x : A → ℝ) (a : V → ℝ)
variable (Q : Meshed L ι) (U : Meshed L κ) (δ : ℝ)

structure Explore : Prop extends scene : HighScene D W lab P anchor x a U where
  mesh : Q.Good
  lowFine : Q.Fine (δ / 4)
  highFine : U.Fine δ
  labels (g : L) : g ∈ U.S
  period : U.I.span = W.L anchor
  cut : P.BackCut Q U
  lower : P.τ ≤ δ
  upper : δ ≤ 1 / 16
  weather : Weather P (fun _ => True)
  away : U.I.hi ≤ Q.I.lo
  close : Q.I.hi - U.I.lo ≤ 2 * P.R
  errLow : P.R ^ 20 * exp ((U.I.hi - Q.I.lo)/2) ≤ δ / 4
  errHigh : P.R ^ 20 * exp ((U.I.hi + Q.I.hi)/2) ≤ δ * Q.vert
  strong : P.Strong Q.toSide U.toSide
  step : Q.lowOrd P.d ≤ δ * U.highOrd P.H

namespace Explore

variable {D W lab P anchor x a Q U δ}

open Classical in
def window (_ : Explore D W lab P anchor x a Q U δ) (I : Seg) : Finset V :=
  univ.filter fun v =>
    v ∈ P.active ∧ P.logP v ∈ Set.Icc (I.lo-U.I.hi) (I.hi-U.I.lo)

open Classical in
def probe (h : Explore D W lab P anchor x a Q U δ) (I : Seg) (v : V) : ℝ :=
  if v ∈ h.window I then
    (1-δ) * U.highOrd P.H * exp I.hi * (P.logP v * exp (-P.logP v))
  else 0

variable (h : Explore D W lab P anchor x a Q U δ)
include h

lemma mem_window {I v} : v ∈ h.window I ↔
    v ∈ P.active ∧ P.logP v ∈ Set.Icc (I.lo-U.I.hi) (I.hi-U.I.lo) := by
  simp [window]

lemma δ_pos : 0 < δ := h.τ_pos.trans_le h.lower

lemma trimmed : 0 ≤ 1 - δ := by linarith only [h.upper]

lemma short_low (z) : W.Short (mask lab Q z) := by
  rw [World.Short, h.span_mask h.mesh z]
  exact (h.lowFine.seg_span z).trans (by linarith only [h.upper, h.span])

variable [Finite L]

lemma w_pos : 0 < Q.lowOrd P.d := h.mesh.lowOrd_pos h.d_pos

lemma nonneg (I) : 0 ≤ h.probe I := by
  intro v
  rw [Pi.zero_apply, probe]
  split
  next hv =>
    exact mul_nonneg (mul_nonneg (mul_nonneg h.trimmed h.u_pos.le) (exp_pos _).le)
      (mul_nonneg (h.logP_pos v (h.mem_window.mp hv).1).le (exp_pos _).le)
  exact le_rfl

lemma mono {I K} (hle : I ≤ K) : h.probe I ≤ h.probe K := by
  intro v
  rw [probe]
  split
  next hv =>
    obtain ⟨ha, hl, hr⟩ := h.mem_window.mp hv
    have hv' := h.mem_window.mpr ⟨ha,
      (sub_le_sub_right hle.1 _).trans hl,
      hr.trans (sub_le_sub_right hle.2 _)⟩
    rw [probe, ite_eq_left hv']
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hle.2) (mul_nonneg h.trimmed h.u_pos.le))
      (mul_nonneg (h.logP_pos _ ha).le (exp_pos _).le)
  exact h.nonneg K v

lemma density : U.density = 1 := by
  let := Fintype.ofFinite L
  have he : U.S = univ := eq_univ_of_forall h.labels
  have hp := h.high.card_pos
  rw [Side.density, Nat.card_eq_fintype_card, ← card_univ, ← he, div_self hp.ne']

lemma horiz : U.horiz = U.I.span := by rw [Side.horiz, h.density, mul_one]

lemma horizontal : U.highOrd P.H * U.I.span = P.H :=
  h.horiz ▸ h.high.highOrd_mul_horiz _

lemma count {I : Seg} (hp : I.Pos) (hle : I ≤ Q.I) :
    ∑ v ∈ h.window I, P.n v * (P.logP v * exp (-P.logP v)) ≤
      U.I.span + I.span + δ / 4 := by
  obtain ⟨g, hg⟩ := h.high.labels
  have hh := (h.weather false (S := U.S) trivial
    (sub_nonneg.mpr (h.away.trans hle.1))
    (sub_le_sub hp.lt.le h.high.pos.lt.le)
    ((sub_le_sub_right hle.2 _).trans h.close)
    Set.Ioo_subset_Icc_self (Set.Subset.refl _) g).1
  have he : P.fan false U.S (Set.Icc (I.lo-U.I.hi) (I.hi-U.I.lo)) g = h.window I := by
    ext v; simp [Route.fan, window, h.labels]
  rw [he, show (I.hi-U.I.lo)-(I.lo-U.I.hi) = U.I.span + I.span by unfold Seg.span; ring,
    ← Side.density, h.density, mul_one, neg_sub] at hh
  rw [add_comm _ (δ/4), ← sub_le_iff_le_add]
  exact (le_trans (le_abs_self _) hh).trans (le_trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by linarith only [hle.1])) (pow_nonneg h.R_pos.le _)) h.errLow)

lemma cost {I : Seg} (hp : I.Pos) (hle : I ≤ Q.I) :
    W.dot (h.probe I) ≤
      (1-δ) * U.highOrd P.H * exp I.hi * (U.I.span + I.span + δ / 4) := by
  classical
  have hm := mul_nonneg (mul_nonneg h.trimmed h.u_pos.le) (exp_pos I.hi).le
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.count hp hle) hm)
  rw [World.dot, ← h.weights]
  simp only [probe, mul_ite, mul_zero, ← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [mul_sum]
  exact sum_le_sum fun _ _ => le_of_eq (mul_left_comm ..)

lemma cost_fine {I : Seg} (hp : I.Pos) (hle : I ≤ Q.I) (hf : I.span ≤ δ / 4) :
    W.dot (h.probe I) ≤ P.H * exp I.rep := by
  have hr : (1-δ) * (U.I.span + I.span + δ/4) ≤ U.I.span * exp (I.rep-I.hi) := by
    have ha : 1-δ/4 ≤ exp (I.rep-I.hi) := by
      apply le_trans _ (add_one_le_exp _)
      rw [Seg.span] at hf
      linarith only [hp.lt_rep, hf]
    apply le_trans (mul_le_mul_of_nonneg_left
      (show U.I.span + I.span + δ/4 ≤ U.I.span + δ/2 by linarith only [hf])
      h.trimmed) (le_trans _ (mul_le_mul_of_nonneg_left ha h.high.pos.span_pos.le))
    rw [h.period]
    nlinarith only [h.anchor_min, h.δ_pos]
  have hb := mul_le_mul_of_nonneg_left hr
    (mul_nonneg h.u_pos.le (exp_pos I.hi).le)
  apply (h.cost hp hle).trans
  nth_rw 2 [← h.horizontal]
  rw [show exp I.rep = exp I.hi * exp (I.rep-I.hi) by rw [← exp_add, add_sub_cancel]]
  convert hb using 1 <;> ring

lemma cap (z : Q.Vert) :
    Q.breadth (Q.lowOrd P.d) z * W.dot (h.probe (Q.seg z)) ≤ Q.lowMass P.vol z := by
  rw [h.mesh.lowMass_eq, h.mesh.cost_eq, mul_left_comm P.H]
  exact mul_le_mul_of_nonneg_left
    (h.cost_fine (h.mesh.seg_pos z) (h.mesh.seg_le z) (h.lowFine.seg_span z))
    (h.mesh.breadth_nonneg h.w_pos.le z)

/-! ### Feeding propagation -/

omit h in
open Classical in
def feed (_ : Explore D W lab P anchor x a Q U δ) (i : U.Vert) (v : V) : ℝ :=
  if v ∈ P.highStar Q.toSide (U.seg i).lo (U.label i) then Q.lowOrd P.d else 0

def observations [Fintype ι] : Sb (D.box x a) :=
  univ.sup fun z => vertex D W x a lab (Q.lowOrd P.d) Q (h.probe (Q.seg z)) z

lemma supply [Fintype ι] :
    Supply D W x a lab P U δ h.observations h.feed := by
  intro i v
  rw [feed]
  split
  case isFalse => exact Or.inl rfl
  rename_i hm
  obtain ⟨hv, lo, hi⟩ := Route.mem_highStar.mp hm
  obtain ⟨z, hz, hz'⟩ := h.mesh.cover lo hi
  have hlo := (h.neat.seg_pos i).lo_mem
  have hin := h.cut.inside (show P.Overlap Q U z i v from
    ⟨hv, (Equiv.eq_symm_apply ..).mp hz', _, hz, Seg.add_mem_shift.mpr hlo⟩)
  refine Or.inr ⟨hv, h.w_pos, h.strong, h.step, ?_⟩
  apply le_sup_of_le (mem_univ z)
  apply le_trans _ (ray_le_row v _)
  refine h.diagram.ray_mono h.x_pos.le h.w_pos.le le_rfl ?_ (h.short_low z) ?_
  · rintro ⟨s, g⟩ hg
    obtain ⟨hs, he⟩ := (h.mem_predMask hv).mp hg
    exact ⟨Seg.mem_mono hin hs, he.trans hz'.symm⟩
  · have hu := Seg.mem_mono (h.neat.seg_le i) hlo
    have hw := (h.mem_window (I := Q.seg z)).mpr
      ⟨hv, by linarith only [hz.1, hu.2], by linarith only [hz.2, hu.1]⟩
    have hs : (U.seg i).hi + P.logP v ≤ (Q.seg z).hi := hin.2
    rw [raw, ← h.logs v hv, probe, ite_eq_left hw]
    calc
      _ ≤ (1-δ) * (U.highOrd P.H * exp ((Q.seg z).hi + -P.logP v) * P.logP v) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hs])) h.u_pos.le)
          (h.logP_pos v hv).le) h.trimmed
      _ = _ := by rw [exp_add]; ring

lemma credit (i : U.Vert) :
    (1-δ) * U.highMass P.vol i ≤ allowance W P U h.feed i := by
  rw [allowance, h.neat.highMass_eq, ← mul_assoc, mul_comm ((1-δ) * P.d)]
  apply mul_le_mul_of_nonneg_left _ (h.neat.breadth_nonneg h.u_pos.le i)
  have hl := Seg.mem_mono (h.neat.seg_le i) (h.neat.seg_pos i).lo_mem
  have hw := h.weather.raw_high Q.toSide trivial h.mesh.pos
    (hl.2.le.trans h.away) ((sub_le_sub_left hl.1 _).trans h.close) (U.label i)
  let F := P.highStar Q.toSide (U.seg i).lo (U.label i)
  have hh : (1-δ) * Q.vert ≤
      exp (U.seg i).lo * ∑ v ∈ F, P.n v * P.logP v := by
    have hd := (abs_le.mp (hw.trans ((mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by linarith only [hl.2])) (pow_nonneg h.R_pos.le _)).trans h.errHigh))).1
    unfold F; linarith only [hd]
  calc
    (1-δ) * P.d = Q.lowOrd P.d * ((1-δ) * Q.vert) := by
      rw [mul_left_comm, h.mesh.lowOrd_mul_vert]
    _ ≤ _ := mul_le_mul_of_nonneg_left hh h.w_pos.le
    _ ≤ _ := by
      classical
      simp only [World.dot, feed, raw, ← h.weights, ite_mul, zero_mul, mul_ite,
        mul_zero, ← sum_filter, filter_mem_eq_inter, univ_inter]
      rw [← mul_assoc, mul_sum]
      refine sum_le_sum fun v hv => ?_
      have ha := (Route.mem_highStar.mp hv).1
      rw [← h.logs v ha, mul_left_comm _ (P.n v)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (h.neat.seg_pos i).lt.le) h.w_pos.le)
        (h.logP_pos v ha).le) (h.npos v).le

lemma lower_bound [Fintype ι] [Fintype κ] [Finite G] [Nonempty G] :
    P.vol - (5 * δ * P.vol + P.price) ≤ rk h.observations := by
  have hr := h.core_period h.period.le (by rw [← h.period, h.horizontal])
  have hb := h.burns h.lower h.upper h.highFine (loss := 0) (by rw [sub_zero, hr]) h.supply
  have hv := (sum_le_sum fun i _ => le_min
    (mul_le_of_le_one_left (h.neat.highMass_pos h.vol_pos i).le
      (sub_le_self _ h.δ_pos.le)) (h.credit i)).trans hb
  rw [← mul_sum, h.neat.sum_highMass] at hv
  linarith only [hv]

end Explore

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

/-!
# Probing the low vertices

Choosing parameters for exploration, given a Platform.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Restr Real Finset

variable {L : Type}

namespace Scale

/-- Exploring with U starting at -Z, in a single period. -/
structure Launch (s : Scale) (Q U : Side L) (Z : ℝ) : Prop extends s.Valid where
  low : s.Soft Q
  far : s.R^2 ≤ Z
  good : U.Good
  lo : U.I.lo = -Z
  span_min : 1 ≤ U.I.span
  span_max : U.I.span ≤ s.R
  horiz : U.horiz = U.I.span

namespace Launch

variable {s : Scale} {Q U : Side L} {Z : ℝ} (h : s.Launch Q U Z)
include h

lemma ten : 1000 * s.R ≤ Z := by growth [h.large_1000, h.far]

lemma hi : U.I.hi ≤ -Z + s.R := by
  have hh := h.span_max
  rw [Seg.span, h.lo] at hh
  linarith only [hh]

lemma away : U.I.hi ≤ Q.I.lo := by linarith only [h.hi, h.low.lo, h.ten, h.one]

lemma close : Q.I.hi - U.I.lo ≤ 2 * Z := by linarith only [h.lo, h.low.hi, h.ten, h.one]

lemma bound : Z^40 ≤ exp (Z/8) := by growth [h.ten, h.large]

lemma lower : exp (-Z/4) ≤ s.trim := by
  apply le_trans _ (h.τ_min.trans h.τ_trim)
  exact exp_le_exp.mpr (by linarith only [h.ten, h.one])

lemma price :
    5 * s.trim * s.vol + Z^40 * exp (-Z/4) * s.vol ≤ s.price := by
  rw [← add_mul, Scale.price, trim]
  apply mul_le_mul_of_nonneg_right _ h.vol_pos.le
  rw [← add_halves (s.R ^ 40 * s.τ)]
  apply add_le_add
  · growth [h.τ_pos, h.large_1000]
  · growth [h.ten, h.bound, h.τ_min, h.large_1000]

lemma errLow :
    Z^20 * exp ((U.I.hi - Q.I.lo)/2) ≤ s.trim / 4 := by
  growth [h.bound, h.ten, h.one, h.hi, h.low.lo, h.τ_min.trans h.τ_trim]

variable [Finite L]

lemma errHigh :
    Z^20 * exp ((U.I.hi + Q.I.hi)/2) ≤ s.trim * Q.vert := by
  growth [h.bound, h.ten, h.one, h.hi, h.low.hi, h.τ_min.trans h.τ_trim,
    h.low.vert_min h.toValid]

lemma u_pos : 0 < U.highOrd s.H := h.good.highOrd_pos h.H_pos

lemma u_le : U.highOrd s.H ≤ exp s.R := by
  growth [h.u_pos, h.H_max, h.good.highOrd_mul_horiz s.H,
    h.span_min.trans h.horiz.ge]

lemma step : Q.lowOrd s.d ≤ s.trim * U.highOrd s.H := by
  growth unfold [trim] [h.u_pos, h.low.ord, h.good.highOrd_mul_horiz s.H,
    h.horiz.le.trans h.span_max, h.one, h.τ_pos]

lemma fit :
    (U.highOrd s.H)^2 * exp U.I.hi ≤ exp (-Z/4) * s.vol := by
  growth unfold [vol] [h.u_pos, h.u_le, h.H_min, h.d_min, h.one, h.ten, h.hi]

lemma strong :
    (U.highOrd s.H)^3 * exp U.I.hi ≤ exp (-Z/4)^2 * s.vol * Q.lowOrd s.d := by
  growth unfold [vol] [h.u_pos, h.u_le, h.H_min, h.d_min, h.one, h.ten, h.hi,
    h.low.ord_min h.toValid]

lemma cost :
    (1-s.trim) * U.highOrd s.H * exp Q.I.hi * (U.I.span + Q.I.span + s.trim / 4) ≤
      exp (100 * s.R) := by
  have hh : U.I.span + Q.I.span + s.trim / 4 ≤ 4 * s.R := by
    have hq : Q.I.span ≤ 2 * s.R := by rw [Seg.span]; linarith only [h.low.lo, h.low.hi]
    linarith only [hq, h.span_max, h.one, h.trim_le]
  growth [hh, h.u_pos, h.u_le, h.low.hi, h.one, h.trim_pos, h.trim_le]

end Launch

lemma launch [Fintype L] {s : Scale} {Q : Side L} {Z t : ℝ}
    (h : s.Valid) (l : s.Soft Q) (hz : s.R^2 ≤ Z)
    (ht : 1 ≤ t) (ht' : t ≤ s.R) :
    ∃ U, s.Launch Q U Z ∧ (∀ g, g ∈ U.S) ∧ U.I.span = t := by
  let U : Side L := ⟨⟨-Z, -Z+t⟩, univ⟩
  have he : U.I.span = t := by simp [U, Seg.span]
  refine ⟨U, ⟨h, l, hz, ⟨show -Z < -Z+t by linarith only [ht],
    l.labels.mono (subset_univ _)⟩, rfl, ht.trans he.ge, he.le.trans ht', ?_⟩, mem_univ, he⟩
  rw [Side.horiz, Side.density, show U.S = univ from rfl, card_univ,
    ← Nat.card_eq_fintype_card, div_self l.natCard_pos.ne', mul_one]

end Scale

variable {V A G ι : Type} [Fintype V] [Fintype A] [Fintype ι]
variable {C : Ac} [Abel C] [Measured C]
variable {D : Diagram C V A G} {W : World V A G} {lab : G → L}
variable {P : Route V L} {anchor : V} {Reg : Finset L → Prop}

theorem Platform.probes [Finite L] [Finite G] [Nonempty G]
    (h : Platform D W lab P anchor Reg)
    {x a} (hx : width x = P.H) (ha : W.degree a = P.d)
    {Q : Meshed L ι} (l : P.Soft Q.toSide) (m : P.Detail Q) :
    ∃ (t : V → ℝ) (b : Q.Vert → V → ℝ),
      Affordable W P.R t ∧ (∀ z, 0 ≤ b z) ∧ (∀ z, b z ≤ t) ∧
      (∀ z, Q.breadth (Q.lowOrd P.d) z * W.dot (b z) ≤ Q.lowMass P.vol z) ∧
      P.vol - P.price ≤
        rk (univ.sup fun z => vertex D W x a lab (Q.lowOrd P.d) Q (b z) z) := by
  let := Fintype.ofFinite L
  obtain ⟨Z, hz, active, g, w⟩ := h.far
  obtain ⟨S, p, hS, hp⟩ := Scale.launch h.toValid l hz h.anchor_min h.anchor_max
  have high : (P.far Z active).High S :=
    ⟨p.good, p.lo.ge, show S.I.hi ≤ Z by linarith only [p.ten, p.one, p.hi], p.fit⟩
  have hc : (Nat.card ι : ℝ) ≤ exp (100 * Z) :=
    m.count.trans (exp_le_exp.mpr (by linarith only [p.ten, p.one]))
  obtain ⟨B, d, cut⟩ := g.high_board hc p.good high.lo high.hi Q
  have e : Explore D W lab (P.far Z active) anchor x a Q (B.high S) P.trim :=
    { scene := ⟨g, hx, ha, high, d.neat⟩
      mesh := m.good
      lowFine := m.resolution.mono (h.η_le.trans (by
        growth unfold [Scale.trim] [h.one, h.τ_pos]))
      highFine := d.resolution.mono (g.η_le.trans p.lower)
      labels := hS
      period := hp
      cut := cut
      lower := p.lower
      upper := h.trim_le
      weather := w
      away := p.away
      close := p.close
      errLow := p.errLow
      errHigh := p.errHigh
      strong := p.strong
      step := p.step }
  exact ⟨e.probe Q.I, fun z => e.probe (Q.seg z),
    ⟨e.nonneg _, (e.cost l.pos le_rfl).trans p.cost⟩, fun _ => e.nonneg _,
    fun z => e.mono (m.seg_le z), e.cap, (sub_le_sub_left p.price _).trans e.lower_bound⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
