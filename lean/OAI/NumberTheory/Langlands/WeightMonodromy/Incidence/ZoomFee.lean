module

import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Detail
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Expense
import OAI.NumberTheory.Langlands.Band.Pieces
import OAI.NumberTheory.Langlands.BandGrid
import OAI.NumberTheory.Langlands.WeightMonodromy.RayBasic
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.ZoomLaw
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Price
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Climate
import OAI.NumberTheory.Langlands.RankAdapters
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# High-resolution fees

The arithmetic-budget fee depends linearly on the **log** mesh
count. Charge this against the stronger fitting hypothesis of
the deep sides.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Real Restr Finset

variable {ι : Type} {C : Ac} [Abel C] [Measured C]

/-! Localization, as in Patch, except we decouple the cost of
localization from the bound on mesh count. -/

private lemma bin {L : Type} {Q : Meshed L ι} (g : Q.Good) (hf : Q.Fine (1 / 16))
    {R : ℝ} (lo : -R ≤ Q.I.lo) (hi : Q.I.hi ≤ R)
    {X : C} {Y : Q.Vert → Sb X} {m : Q.Vert → ℝ} {e : ℝ} (he : 0 ≤ e)
    (hg : ∀ t : Finset Q.Vert, t.Nonempty → Q.Patch t (1 / 10) →
      rk (t.sup Y) ≤ ∑ i ∈ t, m i + e)
    (s : Finset Q.Vert) :
    rk (s.sup Y) ≤ ∑ i ∈ s, m i + (64 * R + 1) * e := by
  classical
  have hl j : -R ≤ (Q.seg j).lo := lo.trans (g.seg_le j).1
  suffices h : ∀ (n : ℕ) (u : Finset Q.Vert),
      (∀ j ∈ u, (Q.seg j).lo < -R + n / 32) →
      rk (u.sup Y) ≤ ∑ i ∈ u, m i + n * e by
    apply le_trans (h ⌈64 * R⌉₊ s ?_)
    · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one
        (by linarith only [lo, hi, g.pos.lt])).le he)
    intro j _
    linarith only [Nat.le_ceil (64 * R), hi, (g.seg_le j).2, (g.seg_pos j).lt]
  intro n
  induction n with
  | zero =>
    intro u hu
    rw [show u = ∅ by
      ext j
      specialize hu j
      simp only [notMem_empty, iff_false]
      intro hj
      linarith only [hu hj, hl j]]
    simp [Sb.rk_bot]
  | succ n ih =>
    intro u hu
    let a := -R + n / 32
    let p (j) := (Q.seg j).lo < a
    let b := u.filter p
    let c := u.filter (fun j => ¬ p j)
    have hs : b ∪ c = u := filter_union_filter_not_eq _ _
    have hp : Q.Patch c (1 / 10) := by
      refine ⟨a, fun j hj => ⟨le_of_not_gt (mem_filter.mp hj).2, ?_⟩⟩
      have f := hf.seg_span j
      rw [Seg.span] at f
      dsimp [a]
      push_cast at hu
      linarith only [f, hu j (mem_filter.mp hj).1]
    have hc : rk (c.sup Y) ≤ ∑ i ∈ c, m i + e := by
      rcases c.eq_empty_or_nonempty with h | h
      · simpa [h, Sb.rk_bot] using he
      exact hg c h hp
    rw [← hs, sup_union, sum_union (show Disjoint b c from disjoint_filter_filter_not _ _ _)]
    refine ((isRank_rk (Sb.rk_bot _)).sup_le ..).trans
      ((add_le_add (ih b fun _ h => (mem_filter.mp h).2) hc).trans_eq ?_)
    push_cast
    ring

section arithmetic

variable {K : GField} {s : Scale} {d b : ℝ}

/-- Scalar bound in a deep patch. -/
private lemma patch (h : s.Valid) (hd : 1 ≤ d) (hb : b ≤ s.R)
    {w a : ℝ} (deep : d * w^2 * exp a ≤ s.τ * s.vol)
    {J : Band K.G} (ha : J.right ≤ a) :
    Budget.normal b w J (s.R^2 * d) (s.R^2) ≤ s.price / s.R^2 := by
  growth unfold [Budget.normal, Scale.price]
    [h.large, h.τ_pos, h.vol_pos, hd, hb, deep, ha]

private lemma fits (h : s.Valid) (hd : 1 ≤ d) (hd' : d ≤ exp s.R)
    {L F T w : ℝ} (hb : b ≤ s.R) (hL : L ≤ s.R)
    (ha : F ≤ exp (1000 * s.R)) (ht : T ≤ exp (1000 * s.R))
    (hw : exp (-2 * s.R) ≤ w)
    {J : Band K.G} (hj : -s.R ≤ J.right) (hp : J.PiecesLE (exp (100 * (s.R * d)))) :
    Budget.Fits b L s.H F T w J (s.R^2 * d) (s.R^2) := by
  have r : s.R ≤ s.R^2 := by nlinarith only [h.large]
  exact {
    threshold := hb.trans r
    anchor := hL.trans r
    cap := by growth [hd', h.large]
    nonneg := mul_nonneg (sq_nonneg _) (by linarith only [hd])
    pieces := hp.mono (exp_le_exp.mpr <| by growth [h.large, hd])
    width := by growth [hw, h.H_max, h.large]
    height := by growth [hw, hj, ht, ha, h.large] }

variable {V A : Type} [Fintype V] [Fintype A]

/-- Full order fee controlled on all vertex sets. -/
@[expose] public def Coffer (D : Diagram C V A K.G) (W : World V A K.G)
    (s : Scale) (d : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] {Q : Meshed K.G ι} {x a t} {w : ℝ},
    Q.Good → -s.R ≤ Q.I.lo → Q.I.hi ≤ s.R → Q.Quality (s.R * d) s.η →
    exp (-2 * s.R) ≤ w → d * w^2 * exp Q.I.hi ≤ s.τ * s.vol →
    width x = s.H → 0 ≤ W.degree a → W.degree a ≤ exp (1000 * s.R) →
    Paid W s.R t → ∀ S : Finset Q.Vert,
    rk (S.sup (vertex D W x a id w Q t)) ≤
      ∑ i ∈ S, (s.H * Q.cost w i + W.degree a * Q.breadth w i) + s.price/2

public lemma coffer_arith (h : s.Valid) (hd : 1 ≤ d) (hd' : d ≤ exp s.R)
    (hb : b ≤ s.R) (hr : log (NumberField.rootDiscr K) ≤ s.R)
    {r : Request K K} (hl : log r.anchor.val ≤ s.R)
    {D : Diagram C r.V r.A K.G} (hv : D.Valid r.world)
    (bd : D.Bounded r.world (r.budget b)) :
    Coffer D r.world s d := by
  intro j _ Q x a t w g lo hi q wt deep hx ha ha' ht S
  have eh : 0 ≤ s.price / s.R^2 := div_nonneg h.price_pos.le (sq_nonneg _)
  refine (bin g (q.fine.mono h.η_sixteenth) lo hi
    (m := fun i => s.H * Q.cost w i + _ * Q.breadth w i)
    eh ?_ S).trans (add_le_add le_rfl ?_)
  case refine_2 => growth [h.large, h.price_pos]
  intro u hu hp
  have lab := uniform_res (show K ≤ K from le_rfl)
  rw [GField.res_refl] at lab
  have hs : r.world.Short (u.sup (mask id Q)) :=
    (hp.span (by norm_num) id).trans le_rfl
  have pc := (pieces_sup_mask id u).mono q.count
  have rt := g.right lab hu
  have hw := (exp_pos _).trans_le wt
  have x0 := h.H_pos.le.trans hx.ge
  apply le_trans (rk_mono (Finset.sup_le
    (fun i hi => hv.row_mono x0 hw.le le_rfl (le_sup hi) hs le_rfl)))
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← lab.mass_sup_mask g,
    ← lab.cost_sup_mask g, ← hx]
  refine (bd.row_rank x0 ha ht.nonneg hw hs ?_).trans
    (add_le_add le_rfl (patch h hd hb deep rt.2))
  rw [hx]
  refine ⟨_, _, fits h hd hd' hb hl ha' ht.cost wt (lo.trans rt.1) pc,
    .inl ⟨⟨K, le_rfl, hr.trans ?_, u.sup (mask id Q), ?_⟩, rfl⟩⟩
  · growth [h.large, hd]
  · rw [GField.res_refl]
    exact sup_mask_comap _ _

private lemma repay (h : s.Valid) {Q : Side K.G} (g : Q.Good)
    (lo : -s.R ≤ Q.I.lo) (hi : Q.I.hi ≤ s.R) {w : ℝ}
    (fit : w^2 * exp Q.I.hi ≤ s.τ * s.vol) :
    (w * Q.horiz) * (w * Q.vert) ≤ s.price/2 :=
  (g.cross_bound lo hi w).trans (by
    rw [mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_left fit (by linarith only [h.large]))
    growth unfold [Scale.price] [h.large, h.τ_pos, h.vol_pos])

variable [Fintype ι] {D : Diagram C V A K.G} {W : World V A K.G}
variable {Q : Meshed K.G ι} {x : A → ℝ} {a t : V → ℝ}

public lemma Coffer.boosted (c : Coffer D W s d)
    (h : s.Valid) (q : s.DeepLow d Q)
    (hx : width x = s.H)
    (ha : 0 ≤ W.degree a) (ha' : W.degree a ≤ exp (1000 * s.R))
    {b} (hb : W.degree a = s.d + b)
    (ht : Paid W s.R t) (S : Finset Q.Vert) :
    rk (S.sup (vertex D W x a id (Q.lowOrd s.d) Q t)) ≤
      ∑ i ∈ S, (Q.lowMass s.vol i + Q.breadth (Q.lowOrd s.d) i * b) + s.price := by
  have g := q.quality.good q.low.toGood
  apply (c g q.low.lo q.low.hi q.quality (q.low.ord_min h) q.deep hx ha ha' ht S).trans
  simp_rw [g.lowMass_eq]
  rw [sum_add_distrib, sum_add_distrib, hb, ← mul_sum (a := s.d + b), ← sum_mul]
  have fee := repay h q.low.toGood q.low.lo q.low.hi q.low.fit
  rw [q.low.lowOrd_mul_vert] at fee
  have cost := g.sum_breadth_le (q.low.lowOrd_pos h.d_pos).le S
  linarith only [fee, mul_le_mul_of_nonneg_left cost h.d_pos.le]

public lemma Coffer.low (c : Coffer D W s d)
    (h : s.Valid) (q : s.DeepLow d Q)
    (hx : width x = s.H) (ha : W.degree a = s.d)
    (ht : Paid W s.R t) (S : Finset Q.Vert) :
    rk (S.sup (vertex D W x a id (Q.lowOrd s.d) Q t)) ≤
      ∑ i ∈ S, Q.lowMass s.vol i + s.price := by
  simpa only [mul_zero, add_zero] using
    c.boosted h q hx (h.d_pos.le.trans ha.ge)
      (by linarith only [ha, h.cap_d, h.d_pos]) (b := 0) (by rw [ha, add_zero]) ht S

public lemma Coffer.high (c : Coffer D W s d)
    (h : s.Valid) (q : s.DeepHigh d Q)
    (hx : width x = s.H) (ha : W.degree a = s.d)
    (ht : Paid W s.R t) (S : Finset Q.Vert) :
    rk (S.sup (vertex D W x a id (Q.highOrd s.H) Q t)) ≤
      ∑ i ∈ S, Q.highMass s.vol i + s.price := by
  have g := q.quality.good q.high.toGood
  apply (c g q.high.lo q.high.hi q.quality (q.high.ord_min h) q.deep hx
    (h.d_pos.le.trans ha.ge) (by linarith only [ha, h.cap_d, h.d_pos]) ht S).trans
  simp_rw [g.highMass_eq]
  rw [sum_add_distrib, ha, ← mul_sum]
  have fee := repay h q.high.toGood q.high.lo q.high.hi q.high.fit
  rw [q.high.highOrd_mul_horiz] at fee
  have cost := g.sum_cost_le (q.high.highOrd_pos h.H_pos).le S
  linarith only [fee, mul_le_mul_of_nonneg_left cost h.H_pos.le]

end arithmetic

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
