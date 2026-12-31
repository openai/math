module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Charting.Plan
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.ZoomLaw
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Rail
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Diagram.Valid.RayShrink
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.SquareBasic

/-!
# Incidence packet assembly

There is no need for a fine mesh at near range. Use the trivial
(one cell) mesh on each side. The Low readings from the short-width
boxes, after grouping by label and replicating, dominate the Low
readings on the fine mesh used in the long-width box.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Charting

open Real Incidence Incidence.Packets Restr

def plain {L : Type} (s : Side L) : Meshed L Unit := ⟨s, fun _ => s.I⟩

lemma quality_plain {L : Type} {s : Side L} (h : s.Good) (hs : s.I.span ≤ 1 / 16)
    {R : ℝ} (hr : 1 ≤ R) :
    (plain s).Quality R (1 / 16) where
  partition := ⟨fun _ => h.pos, fun _ => le_rfl, fun hx => ⟨(), hx⟩, fun _ => Subsingleton.elim _ _⟩
  fine _ := hs
  count := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_unit, Nat.cast_one]
    exact one_le_exp (by linarith only [hr])

namespace Plan

variable {K K₀ : GField} (p : Plan K K₀)
variable {V A : Type} [Fintype V] [Fintype A]
variable {C : Ac.{0}} [Abel C] [Measured C] (v : Venue K V A C)

def reg := RegularSet K p.R

abbrev upper (g : K₀.G) := plain (p.top g)
abbrev whole (i : Fin p.k) := plain (p.low i)

abbrev obs (x : A → ℝ) (a : V → ℝ) i :=
  (v.atlas p.long x a).low (p.Q i)

/-- Venue has all scales and high resolution. -/
structure Ready : Prop extends Armed v p.reg p.bad p.T p.R where
  resolve : Resolution v p.reg p.long p.Λ

lemma full : p.reg Finset.univ :=
  ⟨K₀, p.le, p.deg, by simp⟩

lemma fiber (g : K₀.G) : p.reg (p.top g).S := by
  change p.reg (Packets.fiber p.le g)
  exact ⟨K₀, p.le, p.deg, fun x y e => by simp [Packets.fiber, e]⟩

def Close (g : K₀.G) (b : K.G) (w : (p.upper g).Vert) : Prop :=
  ∃ q, Frob p.bad b ((p.upper g).label w) q ∧ log q.q ≤ 200 * p.q

/-- A big box is aligned with all the near squares. -/
structure Base (x : A → ℝ) (a : V → ℝ) : Prop extends p.Ready v where
  width : Restr.width x = p.long.H
  degree : v.world.degree a = p.long.d
  near (g) : ∃ Y, ∀ i, ∃ Z m n E w, Square (len C).sb Z m Y n E w p.slack ∧
    (∀ z, p.obs v x a i z ≤ Z ((p.Q i).label z)) ∧
    ∀ b j, 0 < w b j → p.Close g b j

namespace Ready

variable {p v} (h : p.Ready v)
include h

lemma short : Live v p.reg p.bad p.T p.short := h.live rfl p.short_valid
lemma long : Live v p.reg p.bad p.T p.long := h.live rfl p.long_valid

lemma close_of_overlap (g i z j)
    (hp : (v.route p.short).overlapWeight (p.whole i) (p.upper g) z j ≠ 0) :
    p.Close g ((p.whole i).label z) j := by
  obtain ⟨u, b⟩ := Route.exists_overlap hp
  obtain ⟨q, he, hq, σ, hσ⟩ := h.short.screen.prime u b.active
  refine ⟨q, ⟨hq, σ, (hσ _).trans b.label⟩, ?_⟩
  obtain ⟨x, hx, hx'⟩ := b.hit
  have lo : -100 * p.q + log q.q ≤ x := by rw [he]; exact hx'.1
  have hi : x ≤ 1 := hx.2.le.trans (p.low_hi i)
  linarith only [lo, hi, p.q_big]

-- A long low reading projects into the corresponding coarse short-box reading.
-- The same low order (same span and degree) and depths (same R) allow us
-- to compare directly by the mesh inclusion, then shrink the box.
private lemma project {x y : A → ℝ} (hy : y ≤ x) (hw : width y = p.short.H) (a : V → ℝ)
    (i) (z : (p.Q i).Vert) :
    (v.diagram.shrink x a y a).push (p.obs v x a i z) ≤
      (v.atlas p.short y a).low (p.whole i) ((), z.2) := by
  obtain ⟨_, s⟩ := h.short.platform
  have hy' : 0 ≤ width y := hw.symm ▸ p.short_valid.H_pos.le
  have hx : 0 ≤ width x := hy'.trans (Finset.sum_le_sum fun i _ => hy i)
  let w : (p.whole i).Vert := ((), z.2)
  have mask_le : mask id (p.Q i) z ≤ mask id (p.whole i) w :=
    mask_mono ((p.goodQ i).seg_le z) rfl
  have good : (p.whole i).Good :=
    (quality_plain (p.low_good i) ((p.low_span i).le.trans p.δ_le) p.one).good (p.low_good i)
  have slim : v.world.Short (mask id (p.whole i) w) := by
    rw [World.Short, s.span_mask good]
    exact (p.low_span i).le.trans
      (p.δ_le.trans ((by norm_num : (1 / 16 : ℝ) ≤ 1 / 10).trans s.span))
  have pos := (good.lowOrd_pos p.short_valid.d_pos).le
  have obs_le : p.obs v x a i z ≤ (v.atlas p.short x a).low (p.whole i) w :=
    s.diagram.row_mono hx pos le_rfl mask_le slim le_rfl
  exact ((v.diagram.shrink x a y a).push_mono obs_le).trans
    (s.diagram.push_row_le hy hy' le_rfl pos slim le_rfl)

/-- Replicate near squares over all strips of the long box. -/
theorem base : ∃ x a, p.Base v x a := by
  obtain ⟨a, _, ha⟩ := h.short.floor
  obtain ⟨i₀, j₀, h₀⟩ := h.coords
  let r : Rail A := ⟨i₀, j₀, h₀, p.n, p.short.H, p.short_valid.H_pos⟩
  refine ⟨r.big, a, h, r.width_big, ha, ?_⟩
  intro g
  let slot k := v.diagram.shrink r.big a (r.strip k) a
  let shortAtlas k := v.atlas p.short (r.strip k) a
  have crt : (bipro.lift slot).IsIso := r.isIso_box h.short.diagram _
  refine ⟨fun j => combine slot (fun k => (shortAtlas k).high (p.upper g) j), fun i => ?_⟩
  have localSq k : (shortAtlas k).CoarseSquare (v.route p.short) (len C).sb
      (p.whole i) (p.upper g) (p.short.ε * p.short.vol) :=
    (h.short.law (r.width_strip k) ha).coarse (p.low_short i) (p.top_short g) (p.fiber g)
      (quality_plain (p.low_good i) ((p.low_span i).le.trans p.δ_le) p.one)
      (quality_plain (p.top_short g).toGood (p.top_span g).le p.one)
  choose E sq using localSq
  have fee : (∑ _ : Fin r.N, p.short.ε * p.short.vol) ≤ p.slack := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, show r.N = p.n from rfl,
      nsmul_eq_mul, mul_left_comm, p.replicated, mul_one]
    exact p.slack_s
  refine ⟨_, _, _, _, _, (((square_combine crt sq).mono fee).transpose.group_right
    (len C).isRank (p.whole i).label).transpose, ?_, ?_⟩
  · intro z
    let w : (p.whole i).Vert := ((), z.2)
    apply le_trans _ (le_groupSup (p.whole i).label _ w)
    rw [le_combine_iff]
    exact fun k => h.project (r.strip_le_big k) (r.width_strip k) _ _ z
  · intro b j hb
    -- Witness the close-prime relation using a term with positive weight.
    change 0 < groupSum (p.whole i).label
      (fun z => ∑ _ : Fin r.N, (v.route p.short).overlapWeight (p.whole i) (p.upper g) z j) b at hb
    classical
    rw [groupSum_apply] at hb
    by_contra bad
    apply hb.not_ge
    refine Finset.sum_nonpos fun z hz => Finset.sum_nonpos fun _ _ =>
      le_of_not_gt fun hp => ?_
    apply bad
    rw [← (Finset.mem_filter.mp hz).2]
    exact h.close_of_overlap g i z j hp.ne'

end Ready

/-! ## Tickets at full resolution -/

abbrev routeFar := v.route p.long
abbrev main := p.F true

lemma finer : exp (-4 * p.board.R) ≤ p.long.η :=
  exp_le_exp.mpr (show _ ≤ -4 * p.R by linarith only [p.board_le])

namespace Ready
variable {p v} (h : p.Ready v)
include h

lemma deep i b : (p.routeFar v).Deep p.Λ (p.Q i) (p.F b) := by
  refine ⟨⟨p.low_long i, p.low_fit i, { p.qualityQ i with
    fine := fun z => ((p.qualityQ i).fine z).trans p.finer }⟩,
    ⟨p.high_long b, p.high_fit b, { p.qualityF b with
    fine := fun z => ((p.qualityF b).fine z).trans p.finer }⟩, ?_⟩
  have r := h.long.regular
  exact p.board.cut_low (fun u hu => mem_logs (r.logP_integer u hu)
    ((r.logP_le u hu).trans (mul_le_mul_of_nonneg_left p.board_le (by norm_num)))) (p.marks b)

/-- Full-resolution tickets. The prime with nonzero edge weight has
log specified up to the tiny fine mesh, and all primes in the window
appear with the expected weights up to a common factor for this vertex. -/
lemma ticket (i) (z : (p.Q i).Vert) :
    ∃ (t : p.main.Vert → FinPlace ℚ) (f : ℝ),
      (∀ j, (p.routeFar v).lowProb (p.Q i) p.main z j ≠ 0 →
        Frob p.bad ((p.Q i).label z) (p.main.label j) (t j) ∧
        |p.main.pins.slope j + log (t j).q - (p.Q i).pins.slope z| ≤ exp (-p.T ^ 2 - exp p.l)) ∧
      |f - (2 * p.W)⁻¹| ≤ p.target ∧
      ∀ q : FinPlace ℚ, |log q.q - p.T| ≤ p.μ →
        ∑ j, ({q} : Set _).indicator (fun _ => (p.routeFar v).lowProb (p.Q i) p.main z j) (t j) =
          f * weight q := by
  have d := h.deep i true
  have s := h.long.screen
  have g := p.goodQ i
  obtain ⟨t, ht⟩ := s.ticket h.long.regular.toRanged g d.low.quality.fine d.high.quality.fine
  obtain ⟨f, hf, hm⟩ := h.resolve.low_rate d ht s p.full
    (by linarith only [p.sharp, p.target_le]) (fun _ => Finset.mem_univ _) z
  refine ⟨fun j => t (z, j), f, ?_, ?_, ?_⟩
  · intro j hp
    obtain ⟨u, l⟩ := Route.lowProb_link hp
    have L := s.link ht g d.high.quality.fine l
    refine ⟨⟨L.good, L.frob⟩, ?_⟩
    apply le_trans _ (((p.qualityF true).fine.seg_span j).trans p.precise)
    have hx := l.sub_mem (g.seg_pos z).lo_mem
    rw [ht l]
    change |(p.main.seg j).lo + _ - ((p.Q i).seg z).lo| ≤ _
    rw [abs_of_nonpos (by linarith only [hx.1]), Seg.span]
    linarith only [hx.2]
  · have e : p.main.horiz = 2 * p.W := (p.high_horiz true).trans (p.high_span true)
    rw [← e]
    exact hf.trans ((div_le_self (by linarith only [p.long_valid.ε_pos])
      (by rw [e]; linarith only [p.W_one])).trans (by linarith only [p.sharp, p.long_valid.ε_pos]))
  · intro q hq
    apply hm q _ (p.sight i _ (g.pin_mem z) _ hq)
    constructor <;> linarith only [abs_le.mp hq, p.μsmall, p.μone]

end Ready

/-! ## Fit the low layouts into both pictures -/

namespace Base
variable {p v} {x : A → ℝ} {a : V → ℝ} (h : p.Base v x a)
include h

lemma low (i) :
    ∃ L : Layout (v.diagram.box x a) (p.Q i).Vert,
      L.Represents (p.obs v x a i) ∧ L.defect (len C) ≤ 14 * p.long.ε := by
  obtain ⟨L, hL⟩ := (h.resolve.left h.width h.degree (h.deep i true) p.full).exists_layout
  exact ⟨L, hL.represents, hL.defect.trans (by rw [p.normalized, mul_one])⟩

/-- A near high works simultaneously for all the fine low layouts,
after grouping by label. -/
lemma high (L : ∀ i, Layout (v.diagram.box x a) (p.Q i).Vert)
    (hL : ∀ i, (L i).Represents (p.obs v x a i) ∧ (L i).defect (len C) ≤ 14 * p.long.ε)
    (g : K₀.G) :
    ∃ U : Layout (v.diagram.box x a) (p.upper g).Vert,
      U.defect (len C) ≤ exp (-p.q) ∧
      ∀ i, Nonempty (Hem p.bad p.q ((p.Q i).row (L i)) ((p.upper g).row U)) := by
  obtain ⟨Y, pairs⟩ := h.near g
  have getU : ∃ U : Layout (v.diagram.box x a) (p.upper g).Vert,
      U.Supported Y ∧ U.defect (len C) ≤ 14 * p.slack := by
    obtain ⟨_, _, _, _, _, s, _⟩ := pairs 0
    obtain ⟨U, hU⟩ := s.right.exists_layout
    exact ⟨_, hU.supported, hU.defect⟩
  have hr : 14 * p.slack ≤ exp (-p.q) := by unfold slack; linarith only [exp_pos (-p.q)]
  obtain ⟨U, hU, du⟩ := getU
  refine ⟨U, du.trans hr, fun i => ?_⟩
  obtain ⟨Z, m, n, E, w, s, sub, close⟩ := pairs i
  obtain ⟨B, hB⟩ := s.edges.exists_layout
  have budget : 112 * p.slack = exp (-p.q) := by unfold slack; ring
  refine ⟨B, hB.defect.trans hr, ?_, ?_, ?_⟩
  · apply s.left.aligns (hB.supported.map Prod.fst (fun e => s.le_left _ _))
      ((hL i).1.supported.map _ sub)
    change 2 * (B.defect _ + (L i).defect _) + _ ≤ _
    linarith only [budget, hB.defect, (hL i).2, p.slack_l]
  · apply s.right.aligns (hB.supported.map Prod.snd (fun e => s.le_right _ _)) hU
    change 2 * (B.defect _ + U.defect _) + _ ≤ _
    linarith only [budget, hB.defect, du]
  · intro e he
    exact close e.1 e.2 (he.trans_le ((hB.block_le e).trans (s.capped _ _)))

theorem chart : Nonempty (Chart p.le p.bad p.k p.μ p.T p.q p.l (v.diagram.box x a)) := by
  choose L hL using h.low
  choose U du hem using h.high L hL
  choose tag fee link coeff mass using h.ticket
  exact ⟨{
    low i := (p.Q i).row (L i)
    high g := (p.upper g).row (U g)
    far := p.main.pins
    slope_low i z := p.slope_low i _ ((p.goodQ i).pin_mem z)
    slope_far j := p.high_slope _ ((p.goodF true).pin_mem j)
    label_high g j := fiber_label p.le g _ j.2.property
    defect_low i := (hL i).2.trans p.sharp
    defect_high := du
    pair i g := (hem g i).some
    obs i := p.obs v x a i.1 i.2
    prob i := (p.routeFar v).lowProb (p.Q i.1) p.main i.2
    represents i := (hL i).1
    graph := h.resolve.graph h.width h.degree p.Q (ε := p.target) (U' := p.F false)
      (by linarith only [p.sharp, p.long_valid.ε_pos])
      p.target_le (by simp) p.high_disj (fun i => h.deep i true) (fun i => h.deep i false)
      p.full p.full
    prime i := tag i.1 i.2
    link i := link i.1 i.2
    factor i := fee i.1 i.2
    coeff i := coeff i.1 i.2
    mass i := mass i.1 i.2
  }⟩

end Base

theorem from_harbor {Ω : Type} {rate}
    (h : Harbor K p.bad p.T p.R Ω rate) (hz : Reinforced h.venue p.reg p.R) :
    ∃ z : Panel.Normal Ω rate, Nonempty (Chart p.le p.bad p.k p.μ p.T p.q p.l z.X) := by
  have hv : p.Ready h.venue := ⟨h.armed, hz rfl p.long_valid _ p.one_Λ p.Λ_le⟩
  obtain ⟨_, _, w⟩ := hv.base
  exact ⟨h.normal ((hv.long.size w.width w.degree).trans p.normalized), w.chart⟩

end Plan

private lemma round_copies (x : ℝ) (hx : 0 ≤ x) : ∃ n : ℕ, exp x ≤ n ∧ (n : ℝ) ≤ exp (x + 1) := by
  refine ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (exp_pos x).le).le.trans ?_⟩
  rw [exp_add]
  nlinarith only [one_le_exp hx, add_one_le_exp 1]

/-- Frequency incidence from the high resolution incidence theorem. -/
theorem chart_of_zoom (hz : ZoomLaw) : ChartTheorem := by
  intro K₀ bad k μ hb hk hμ
  obtain ⟨b, hb'⟩ := Filter.eventually_atTop.1 (hz bad hb)
  let c := max (max b (exp 1)) (max (K₀.d : ℝ) (max (10 * (μ + k + 10)) (2 ^ 100)))
  have c1 : b ≤ c := (le_max_left _ _).trans (le_max_left ..)
  have c2 : exp 1 ≤ c := (le_max_right _ _).trans (le_max_left ..)
  have c3 : (K₀.d : ℝ) ≤ c := (le_max_left _ _).trans (le_max_right ..)
  have c4 : 10 * (μ + k + 10) ≤ c :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right ..))
  have c5 : 2 ^ 100 ≤ c :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right ..))
  refine ⟨c, by linarith only [c5], ?_⟩
  intro T q l hT hq _ hl hl' K le hk' Ω _ _ rate hr
  have ht : 0 < T := by linarith only [hT, c5]
  have hlog : 1 ≤ log T := (le_log_iff_exp_le ht).mpr (c2.trans hT)
  have qc := (le_mul_of_one_le_right (by linarith only [c5] : 0 ≤ c) hlog).trans hq
  have pol : T ^ 2 ≤ exp (q / 1000) := by
    rw [← log_le_iff_le_exp (by positivity), log_pow]
    push_cast
    have hc : 2000 ≤ c := by linarith only [c5]
    nlinarith only [hq, hc, hlog]
  obtain ⟨n, hn, hn'⟩ := round_copies (T / 2 - 36 * q) (by linarith only [hl, hl', qc, c5])
  have deg : (K₀.d : ℝ) ≤ T ^ 2 := (c3.trans hT).trans
    (le_self_pow₀ (by linarith only [c5, hT]) (by decide))
  let p : Plan K K₀ := ⟨le, bad, k, μ, T, q, l, n, hk, hμ, c5.trans qc,
    by linarith only [c4, qc], hl, hl', deg, pol, hn, hn'⟩
  have rd : log (NumberField.rootDiscr K) ≤ T ^ 2 := by
    simpa only [Real.rpow_two] using hk'.rd
  obtain ⟨h, hz'⟩ := hb' T (c1.trans hT) p.R le_rfl K hk'.unram rd Ω rate hr
  exact p.from_harbor h hz'

end OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Charting
