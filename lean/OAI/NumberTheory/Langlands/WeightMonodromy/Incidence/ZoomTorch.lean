module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.ZoomRemote
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.ZoomFee
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Assembly
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.IncidenceLaw.AtlasGraph
import OAI.NumberTheory.Langlands.RankAdapters
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Dot
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Assembling a high-resolution graph

As in Assembly, we have low mixers via the rectangle principle
and the auxiliary detection, and hence incidence squares.
We need just this orientation of erasure here.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
open Real Restr Finset Packets

variable {K : GField} {V A ι κ : Type} [Fintype V] [Fintype A]
variable {C : Ac.{0}} [Abel C] [Measured C]
variable {D : Diagram C V A K.G} {W : World V A K.G}
variable {P : Route V K.G} {anchor : V} {Reg : Finset K.G → Prop}
variable {x : A → ℝ} {a : V → ℝ} {Q : Meshed K.G ι} {U : Meshed K.G κ} {d : ℝ}

private lemma Scale.DeepLow.good {s : Scale} (q : s.DeepLow d Q) :
    Q.Good := q.quality.good q.low.toGood

private lemma Scale.DeepHigh.good {s : Scale} (u : s.DeepHigh d U) :
    U.Good := u.quality.good u.high.toGood

namespace Bench
variable (h : Bench D W id P anchor Reg x a)
include h
variable [Fintype ι]

private lemma deep_mix (d1 : 1 ≤ d)
    (r : Remote D W id P anchor d) (c : Coffer D W P.toScale d)
    (q : P.DeepLow d Q) :
    Mixes (LowPiece D W x a id P Q (P.boost Q.toSide)) rk
      (Q.lowMass P.vol) (16 * P.price) := by
  obtain ⟨s, b, hs, hb, hbs, cap, det⟩ :=
    h.probes_remote r h.width_eq h.degree_eq (q.low.soft h.toValid) q.good q.quality
  have g := h.boost Q.toSide
  have ht := hs.triple hs g h.one
  have le : P.R ≤ P.R * d := le_mul_of_one_le_right h.R_pos.le d1
  have n : Q.Neat (P.R * d) :=
    Meshed.Quality.neat ⟨q.quality.partition,
      q.quality.fine.mono h.η_sixteenth, q.quality.count⟩ q.low.toGood
      ((neg_le_neg le).trans q.low.lo) (q.low.hi.trans le)
  have hw := q.good.lowOrd_pos h.d_pos

  apply Rectangle.mixes (b := b) (t := s + s + P.boost Q.toSide)
  refine {
    valid := h.diagram
    pos := h.pos
    width_nonneg := h.width_nonneg
    degree := h.degree_nonneg
    order := hw.le
    short := fun i _ => n.short h.toUniformLabels h.span i
    aux := fun i _ => hb i
    boost := g.nonneg
    depths := fun i _ => add_le_add (add_le_add (hbs i) (hbs i)) le_rfl
    lower := by rw [n.sum_lowMass]; exact det
    fee := ?_
    interp := ?_
    upper := fun S _ =>
      c.low h.toValid q h.width_eq h.degree_eq ht S
    boosted := ?_ }
  · apply le_trans (sum_nonpos fun i _ => ?_) h.price_pos.le
    rw [h.mass_mask q.good]
    exact max_le (sub_nonpos.mpr (cap i)) le_rfl
  · intro v hb
    rw [Route.boost] at hb
    split at hb
    case isFalse => exact (lt_irrefl _ hb).elim
    rename_i hv
    have act : v ∈ P.active := by
      by_contra hn
      exact hb.ne (Route.taps_away hn).symm
    refine n.inject h.toUniformLabels h.diagram h.span h.width_nonneg hw.le (h.ordinary act)
      ?_ ?_ ((n.patch _).mono (hv.trans (h.logs v act).le))
    · rw [← h.logs v act]
      exact h.logP_pos v act
    · rw [← h.logs v act, h.width_eq]
      growth [hw, q.low.ord h.toValid, h.logP_le v act, h.H_pos, h.Rτ_tiny, h.one, h.τ_pos]
  · intro S _
    simp_rw [h.mass_mask q.good]
    refine c.boosted h.toValid q h.width_eq ?_
      (g.degree_cap h.one (h.degree_eq.le.trans h.d_max)) ?_ ht S
    · rw [W.degree_sub]
      exact add_nonneg h.degree_nonneg (W.dot_nonneg h.pos g.nonneg)
    · rw [W.degree_sub, h.degree_eq]

end Bench

private lemma Route.Deep.thin (j : P.Deep d Q U)
    (hp : P.Ranged) : P.Thin Q U where
  toRanged := hp
  lo := j.low.low
  hi := j.high.high
  low_part := j.low.quality.partition
  high_part := j.high.quality.partition
  low_fine := j.low.quality.fine
  high_fine := j.high.quality.fine

private lemma Route.Deep.light (j : P.Deep d Q U) [Fintype κ]
    (hp : P.Regular Reg) (reg : Reg U.S) (z : Q.Vert) :
    Light P.ε (Q.lowMass P.vol z) (P.weight Q U z) :=
  (j.thin hp.toRanged).light_low (hp.low j.low.low j.high.high reg) j.cut z

private lemma Bench.deep_pair (h : Bench D W id P anchor Reg x a) (hp : P.Regular Reg)
    (d1 : 1 ≤ d) (r : Remote D W id P anchor d) (c : Coffer D W P.toScale d)
    [Fintype ι] (q : P.DeepLow d Q) :
    let k := atlas D W id P x a P.taps P.taps
    ∃ M : Mixer (ℝ × K.G) (len C).sb (Q.lowMass P.vol) (P.ε * P.vol),
      ∀ {κ : Type} [Fintype κ] {U : Meshed K.G κ}, P.Deep d Q U → Reg U.S →
        M.Pairing U.region (k.low Q) (k.high U) (U.highMass P.vol)
          (k.edge Q U) (P.weight Q U) P.ε := by
  have m := h.deep_mix d1 r c q
  have m' := m.relax (ε := P.ε * P.vol)
    (by linarith only [h.price_pos, h.price_final])
  refine ⟨m'.mixer (P.lowColor Q), ?_⟩
  intro κ _ U j reg
  have u := j.high
  have l := q.low.soft h.toValid
  have o : Contact D W x id P Q U :=
    ⟨(j.thin hp.toRanged).toOpen,
      h.routed, h.diagram, h.width_nonneg,
      by linarith only [h.span, h.η_sixteenth], q.quality.fine, u.quality.fine⟩
  have cover := h.cover_taps u.high q.low.hi le_rfl
  have y : Catches D W x a id P Q U
      (LowPiece D W x a id P Q (P.boost Q.toSide)) := by
    apply o.catches
    intro z i v b
    have le := Seg.mem_mono (u.good.seg_le i) (b.sub_mem (q.good.seg_pos z).lo_mem)
    rw [Route.boost, ite_eq_left (show Q.I.span ≤ P.logP v by
      linarith only [le.2, l.gap h.toValid u.high, (q.good.seg_le z).1])]
    exact o.depth_le cover z b.active
  refine ⟨?_, o.compatible_low y m', j.light hp reg⟩
  have bright : Bright D W id P x a Q U (17 * P.price) P.price :=
    (o.bright_low (h.weather.low h.toGood l u.high reg) j.cut y m).relax
      (by linarith only [h.price_rain]) h.price_rain
  exact Square.of_upper_bound (len C).isRank
    (fun z => (q.good.lowMass_pos h.vol_pos z).le)
    (fun i => (u.good.highMass_pos h.vol_pos i).le)
    (by rw [q.good.sum_lowMass, h.volume])
    (by rw [u.good.sum_highMass, h.volume])
    (c.low h.toValid q h.width_eq h.degree_eq (h.taps.paid h.one))
    (c.high h.toValid u h.width_eq h.degree_eq (h.taps.paid h.one))
    o.edge_rank (o.edge_left cover h.taps.nonneg) (o.edge_right cover)
    (by rw [h.volume]; exact bright.total) (by rw [h.volume]; exact bright.detect)
    (show 17 * P.price + P.price ≤ _ by linarith only [h.price_pos, h.price_final])

/- Prime rate, like Toll; here for deep connections. -/
namespace Route.Deep
open Classical

variable {tag : Q.Vert × U.Vert → FinPlace ℚ}
variable {bad : Set (FinPlace ℚ)} {T : ℝ}
variable (c : P.Deep d Q U)
include c

omit [Fintype V] in
lemma trimErr (hp : P.Good) :
    |P.factor Q.toSide U.toSide - 1| ≤ 3 * P.ε := by
  have hh := factor_lower hp c.low.low.toGood (c.low.low.ord hp.toValid) c.high.high
  have he : P.R * P.τ ≤ P.ε := by simpa using hp.ε_large 1 (by decide)
  rw [abs_of_nonpos (sub_nonpos.mpr
    (factor_upper hp c.low.low.toGood c.high.high.toGood))]
  linarith only [hh, he]

variable [Fintype κ]

private lemma low_formula (t : P.Ticket Q U tag) (z) (p : FinPlace ℚ) :
    ∑ i ∈ univ.filter (fun i => tag (z, i) = p), P.weight Q U z i =
      Q.lowMass P.vol z * (P.factor Q.toSide U.toSide / U.horiz * Packets.weight p *
        ∑ v ∈ (P.lowStar U.toSide (Q.seg z).lo (Q.label z)).filter
          (P.logP · = log p.q), P.n v) := by
  have he := c.cut.test c.low.good c.high.good (c.low.good.seg_pos z).lo_mem
    (fun i => if tag (z, i) = p then 1 else 0)
    (fun v => if P.logP v = log p.q then 1 else 0)
    (fun i v l => by simp only [t.iff l p])
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter] at he
  rw [he, mul_sum (a := _ * Packets.weight p)]
  refine congrArg (_ * ·) (sum_congr rfl fun v hv => ?_)
  rw [lowShare, (mem_filter.mp hv).2, exp_neg, exp_log (q_pos _),
    Packets.weight, div_eq_mul_inv (log _)]

lemma low_full (t : P.Ticket Q U tag) (s : P.Screen bad T)
    (all : ∀ g, g ∈ U.S) (z) (p : FinPlace ℚ)
    (hp : log p.q ∈ Set.Icc (T/2) (2 * T))
    (hi : (Q.seg z).lo - log p.q ∈ U.I) :
    ∑ i ∈ univ.filter (fun i => tag (z, i) = p), P.weight Q U z i =
      Q.lowMass P.vol z * (P.factor Q.toSide U.toSide / U.horiz * Packets.weight p) := by
  have he : (P.lowStar U.toSide (Q.seg z).lo (Q.label z)).filter
      (P.logP · = log p.q) = P.places (log p.q) := by
    ext v
    rw [mem_filter, mem_lowStar, mem_places]
    exact ⟨fun h => ⟨h.1.1, h.2⟩,
      fun h => ⟨⟨h.1, h.2.symm ▸ hi, all _⟩, h.2⟩⟩
  rw [c.low_formula t, he, s.total p hp, mul_one]

lemma low_rate (t : P.Ticket Q U tag) (s : P.Screen bad T)
    {Reg} (hp : P.Regular Reg) (reg : Reg U.S) (he : P.ε ≤ 1 / 2)
    (all : ∀ g, g ∈ U.S) (z) :
    ∃ r : ℝ, |r - U.horiz⁻¹| ≤ 8 * P.ε / U.horiz ∧
      ∀ p : FinPlace ℚ, log p.q ∈ Set.Icc (T/2) (2 * T) →
        (Q.seg z).lo - log p.q ∈ U.I →
        ∑ i, ({p} : Set _).indicator (fun _ => P.lowProb Q U z i) (tag (z, i)) =
          r * Packets.weight p := by
  let m := Q.lowMass P.vol z
  let f := P.factor Q.toSide U.toSide
  let x := ∑ i, P.weight Q U z i
  have l := c.light hp reg z
  have hm : 0 < m := l.pos
  have hx : 0 < x := l.sum_pos he
  refine ⟨m * f / x / U.horiz, ?_, ?_⟩
  · rw [← one_div, ← sub_div, abs_div, abs_of_pos c.high.good.horiz_pos]
    apply div_le_div_of_nonneg_right _ c.high.good.horiz_pos.le
    rw [div_sub_one hx.ne', abs_div, abs_of_pos hx, div_le_iff₀ hx]
    calc
      _ ≤ |m * f - m| + |m - x| := abs_sub_le _ _ _
      _ ≤ m * (3 * P.ε) + P.ε * m := by
        rw [← mul_sub_one, abs_mul, abs_of_pos hm, abs_sub_comm m]
        exact add_le_add (mul_le_mul_of_nonneg_left (c.trimErr hp.toGood) hm.le) l.total
      _ ≤ _ := by
        have hh : m ≤ 2 * x := l.half he
        linarith only [mul_le_mul_of_nonneg_left hh hp.ε_pos.le]
  · intro p hp hi
    simp only [Set.indicator, Set.mem_singleton_iff, ← sum_filter, lowProb, toProb]
    rw [← sum_div, c.low_full t s all z p hp hi]
    change m * (f / _ * _) / x = _
    ring

end Route.Deep

variable {v : Venue K V A C} {p : Scale}

private lemma resolution (hp : (v.route p).Regular Reg)
    (h : Platform v.diagram v.world id (v.route p) anchor Reg)
    (d1 : 1 ≤ d) (r : Remote v.diagram v.world id (v.route p) anchor d)
    (c : Coffer v.diagram v.world p d) :
    Resolution v Reg p d where
  left hx ha _ _ _ _ _ _ j hu := by
    obtain ⟨_, hm⟩ := (Bench.mk h hx ha).deep_pair hp d1 r c j.low
    exact (hm j hu).square.left
  graph := by
    intro x a hx ha J _ _ idx _ ι κ _ _ ε b Q U U' he he' hb disj j j' reg reg'
    have bench := Bench.mk h hx ha
    let k := v.atlas p x a
    refine mixer_graph (v := fun i => k.low (Q i)) (w := fun i => (v.route p).weight (Q i) U)
      (Sb.rk_bot _) bench.volume h.ε_pos.le he he' hb disj (k.high U) (k.high U') ?_
    intro i
    obtain ⟨M, hm⟩ := bench.deep_pair hp d1 r c (j i).low
    have pair := hm (j i) reg
    refine ⟨_, _, M, fun _ => le_rfl, ?_, pair.pairs, _, (hm (j' i) reg').pairs⟩
    have err := (abs_le.mp (pair.square.left.error univ)).1
    rw [(j i).low.good.sum_lowMass] at err
    apply le_trans _ (mul_le_mul_of_nonneg_right (show (v.route p).ε ≤ ε from
      (le_mul_of_one_le_left h.ε_pos.le (by norm_num)).trans he) h.vol_pos.le)
    exact neg_le_neg_iff.mp (by rw [neg_sub]; exact err)
  low_rate j _ t s := j.low_rate t s hp

public theorem zoom_result [PNT.SharpChebotarev] (hr : RestrictionThm) : ZoomLaw := by
  intro bad hb
  filter_upwards [get_pool hr hb] with T pool R hT K unram rd Ω _ _ rate hrate
  obtain ⟨Z, hz, hsq, hd, hk⟩ :
      ∃ Z ≥ R, R^2 ≤ Z ∧ R * exp R ≤ Z ∧ (K.d : ℝ) ≤ Z :=
    ⟨max (max R (R^2)) (max (R * exp R) K.d), by order, by order, by order, by order⟩
  obtain ⟨r, b, A, exc, ready, armed⟩ := pool R hT K unram rd Ω rate hrate Z hz
  refine ⟨⟨r, b, A, poolVenue r A exc R, armed⟩, ?_⟩
  change Reinforced (poolVenue r A exc R) _ R
  intro p he hp d d1 de
  subst R
  have l := armed.live rfl hp
  obtain ⟨anchor, h⟩ := l.platform
  apply resolution l.regular h d1

  · exact Platform.remote (r := r) (s := p) (bad := exc) h hz hsq
      ((mul_le_mul_of_nonneg_left de hp.R_pos.le).trans hd) hk (rd.trans hz)
      (ready _ (.inr rfl) (hp.distant hz)) A.bounded
  · have rp := ready p (.inl rfl) hp
    change Coffer A.diagram r.world p d
    exact coffer_arith hp d1 de rp.budget rd rp.anchor A.valid A.bounded

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
