module

public import OAI.NumberTheory.Langlands.PNT.PNTSharpChebotarev
import OAI.NumberTheory.Langlands.FinPlace.PrimeWeight
import OAI.NumberTheory.Langlands.LFieldGroup
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Scale.Fit
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Meteor
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Stage
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Settings
import OAI.NumberTheory.Langlands.Lifts
import OAI.Analysis.Langlands.Growth.Tactic
import OAI.NumberTheory.Langlands.Band.Pieces
import OAI.NumberTheory.Langlands.BandGrid
import OAI.NumberTheory.Langlands.RankAdapters
import OAI.NumberTheory.Langlands.WeightMonodromy.RayBasic

/-!
# Building the setting of the incidence engine

From the arithmetic RR budget to our simplified Meter.
Use R² as both log scale and complexity exponent in that budget; then
there is ample room for the widths, degrees and piece counts arising
throughout. For extremely small w, just use crude counting instead.

Then build the Platform, including the far stage.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Real Restr

variable {K P L : GField}

public lemma uniform_res (le : L ≤ K) : UniformLabels (GField.res le) where
  onto := GField.surjective_res le
  size g := MonoidHom.card_fiber_mul (GField.surjective_res le) g

/-! ### Fees after patch-localization -/

variable {R b w d : ℝ}

private lemma normal_patch (hR : 2 ^ 100 ≤ R) (hb : b ≤ R)
    (hw : 0 < w) (I : Seg) (J : Band K.G) (hj : J.right ≤ I.hi) :
    Budget.normal b w J (R^2) (R^2) ≤ Meter.normal R d w I / R ^ 2 := by
  growth unfold [Budget.normal, Meter.normal] [hR, hb, hw, hj]

private lemma tiny_patch (hR : 2 ^ 100 ≤ R) (hb : b ≤ R)
    (hw : 0 < w) (hd : 0 ≤ d) (I : Seg) (J : Band K.G) (hj : J.right ≤ I.hi)
    (hsp : J.span ≤ I.span) :
    Budget.tiny b d w J (R^2) (R^2) ≤ Meter.tiny R d w I / R ^ 2 := by
  rw [Budget.tiny, Meter.tiny, add_div, mul_add]
  apply add_le_add
  · rw [mul_add _ (exp _), mul_add, mul_add, add_div]
    apply add_le_add
    · growth unfold [Meter.normal] [hR, hb, hw, hj]
    · growth unfold [Meter.normal] [hR, hb, hw, hj, hsp, J.span_nonneg]
  · growth [hR, hb, hw, hd]

private lemma fits_patch (r : Request K P) (hR : 2 ^ 100 ≤ R) (hb : b ≤ R)
    (ha : log r.anchor.val ≤ R)
    {H d T w} (hH : H ≤ exp (1000 * R))
    (hd : d ≤ exp (1000 * R)) (ht : T ≤ exp (1000 * R))
    (hw : exp (-2000 * R) ≤ w)
    {J : Band K.G} (hj : -R ≤ J.right) (hp : J.PiecesLE (exp (1000 * R))) :
    Budget.Fits b (log r.anchor.val) H d T w J (R^2) (R^2) := by
  have h : 10000 * R ≤ R^2 := by nlinarith only [hR]
  have h' : R ≤ R^2 := by linarith only [hR, h]
  exact {
    threshold := hb.trans h'
    anchor := ha.trans h'
    cap := by linarith only [add_one_le_exp (R^2)]
    nonneg := sq_nonneg _
    pieces := hp.mono (exp_le_exp.mpr (by linarith only [hR, h]))
    width := by growth [hR, h, hH, hw]
    height := by growth [hR, h, hd, ht, hw, hj]
  }

/-! ### Scalar room for paying -/

private lemma floor_normal (hR : 2 ^ 100 ≤ R) {I : Seg} (hi : -R ≤ I.hi) :
    exp (-250 * R) ≤ Meter.normal R d w I := by
  growth unfold [Meter.normal] [hR, hi]

private lemma floor_tiny (hR : 2 ^ 100 ≤ R) (hd : 0 ≤ d) (hw : 0 ≤ w)
    {I : Seg} (hi : -R ≤ I.hi) (hs : 0 ≤ I.span) :
    exp (-400 * R) ≤ Meter.tiny R d w I := by
  growth unfold [Meter.tiny] [hR, hd, hw, hs, floor_normal (w:=w) (d:=d) hR hi]

private lemma crude_scalar (hR : 2 ^ 100 ≤ R) (hw : 0 ≤ w)
    (hsmall : w ≤ exp (-2000 * R))
    {h} (hh : h ≤ 2 * R) :
    w * h * exp (1000 * R) ≤ exp (-400 * R) := by
  growth [hR, hw, hsmall, hh]

private lemma repaid (hR : 2 ^ 100 ≤ R) {f : ℝ} (hf : 0 ≤ f) :
    (64 * R + 1) * (f / R ^ 2) ≤ f := by
  have h : 64 * R + 1 ≤ R^2 := by nlinarith only [hR]
  rw [← mul_div_assoc, div_le_iff₀ (by nlinarith only [hR])]
  exact (mul_le_mul_of_nonneg_right h hf).trans_eq (mul_comm ..)

/-! ### Crude estimate -/

section

variable {V A G F : Type} [Fintype V] [Fintype A] [Finite G]
variable {C : Ac} [Abel C] [Measured C] {D : Diagram C V A G} {W : World V A G}

/-- Crude vertex rank bound, counting all the rows. -/
public lemma Meshed.Neat.crude
    {ι : Type} [Fintype ι] {Q : Meshed F ι}
    (hq : Q.Neat R) {lab} (hl : UniformLabels (lab : G → F))
    (d : D.Valid W) (hW : 1 / 10 ≤ W.span)
    {x a} (hw : 0 ≤ w) {t T} (ht : 0 ≤ t) (hT : W.dot t ≤ T)
    (s : Finset Q.Vert) :
    rk (s.sup (vertex D W x a lab w Q t)) ≤ w * Q.horiz * T := by
  apply le_trans (rk_mono (Finset.sup_mono (Finset.subset_univ s)))
  apply le_trans ((isRank_rk (Sb.rk_bot _)).finset_sup_le ..)
  rw [← hq.sum_breadth, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  apply le_trans (d.row_rank hw (hq.short hl hW i) ht)
  rw [hl.mass_mask hq.good]
  exact mul_le_mul_of_nonneg_left hT (hq.breadth_nonneg hw i)

end

/-! ### Meter -/

variable {r : Request K P} {C : Ac} [Abel C] [Measured C]
variable {D : Diagram C r.V r.A K.G}

/-- The two meters from the arithmetic budget. -/
public theorem meter_arith (hv : D.Valid r.world)
    (hb : D.Bounded r.world (r.budget b)) (le : L ≤ K)
    (hR : 2 ^ 100 ≤ R) (hc : b ≤ R) (ha : log r.anchor.val ≤ R)
    {fee} (hfee :
      (log (NumberField.rootDiscr L) ≤ R ∧ fee = Meter.normal) ∨
      (log (NumberField.rootDiscr K) ≤ R ∧ fee = Meter.tiny)) :
    Meter D r.world (GField.res le) R fee := by
  intro x hx hx' a hd hd' w hw ι Q _ hq t ht ht' s
  have hl := uniform_res le
  have hi : -R ≤ Q.I.hi := hq.lo.trans hq.pos.lt.le
  have hf : exp (-400 * R) ≤ fee R (r.world.degree a) w Q.I := by
    rcases hfee with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · apply le_trans _ (floor_normal hR hi)
      exact exp_le_exp.mpr (by linarith only [hR])
    · exact floor_tiny hR hd hw hi hq.pos.span_pos.le
  rcases le_total w (exp (-2000 * R)) with small | big
  · apply le_trans (hq.crude hl hv le_rfl hw ht ht' s)
    apply le_trans (crude_scalar hR hw small hq.horiz)
    refine hf.trans (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => ?_))
    exact add_nonneg (mul_nonneg hx (hq.cost_nonneg hw i))
      (mul_nonneg hd (hq.breadth_nonneg hw i))

  · have hf0 := (exp_pos _).le.trans hf
    have hw' := (exp_pos _).trans_le big
    have hs : R ≤ R^2 := by nlinarith only [hR]
    refine (hq.rr hl hv hb le_rfl hx hd hw' ht
      (div_nonneg hf0 (sq_nonneg R)) ?_).trans
        (add_le_add le_rfl (repaid hR hf0))
    intro u hu
    have hp := (pieces_sup_mask (GField.res le) u).mono hq.count
    have hj := hq.good.right hl hu
    have fits := fits_patch r hR hc ha hx' hd' ht' big (hq.lo.trans hj.1) hp
    rcases hfee with ⟨hr, rfl⟩ | ⟨hr, rfl⟩
    · exact ⟨_, normal_patch hR hc hw' _ _ hj.2, _, _, fits,
        .inl ⟨⟨L, le, hr.trans hs, _, sup_mask_comap _ _⟩, rfl⟩⟩
    · exact ⟨_, tiny_patch hR hc hw' hd _ _ hj.2 (hq.good.span _ _),
        _, _, fits, .inr ⟨hr.trans hs, rfl⟩⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

/-! ## Stage and Platform from arithmetic -/

open Real Restr

variable {K P L : GField} {r : Request K P} {bad : Finset Nat.Primes} {s : Scale}

private lemma logp_pos (p : Nat.Primes) : 0 < log p.val :=
  log_pos (by exact_mod_cast p.property.one_lt)

private lemma exp_logp (p : Nat.Primes) : exp (log p.val) = p.val :=
  exp_log (by exact_mod_cast p.property.pos)

private lemma logp_eq {p q : Nat.Primes} (h : log p.val = log q.val) : p = q := by
  apply Subtype.ext
  have he : (p.val : ℝ) = q.val := by rw [← exp_logp, h, exp_logp]
  exact_mod_cast he


private lemma ranged (r : Request K P) (bad) (hs : s.Valid) (le : L ≤ K) :
    (route r bad s (GField.res le)).Ranged where
  toValid := hs
  npos v := v.val.toPlace.weight_pos
  logP_pos v _ := logp_pos v.val.p
  logP_integer v _ := ⟨_, exp_logp v.val.p⟩
  logP_le _ hv := hv.2
  sum_le t := by
    classical
    set Q := route r bad s (GField.res le)
    rcases (Q.places t).eq_empty_or_nonempty with h | ⟨v, hv⟩
    · rw [h, Finset.sum_empty]; exact zero_le_one
    let i : r.V ↪ FinPlace P := Function.Embedding.subtype _
    have he {w} (hw : w ∈ Q.places t) : log w.val.p.val = t :=
      (Finset.mem_filter.mp hw).2.2
    have sub : (Q.places t).map i ⊆ FinPlace.placesOver P v.val.p := by
      intro w hw
      obtain ⟨w, hw', rfl⟩ := Finset.mem_map.mp hw
      exact (FinPlace.mem_placesOver _ _).mpr (logp_eq ((he hw').trans (he hv).symm))
    have h := Finset.sum_le_sum_of_subset_of_nonneg sub
      (fun w _ _ => w.toPlace.weight_pos.le)
    rw [Finset.sum_map, FinPlace.sum_weight_placesOver] at h
    exact h

private lemma anchored (hr : r.anchor ∈ r.primes) : ∃ a : r.V, a.val.p = r.anchor := by
  have h := FinPlace.sum_weight_placesOver P r.anchor
  rcases (FinPlace.placesOver P r.anchor).eq_empty_or_nonempty with he|⟨v, hv⟩
  · simp [he] at h
  · have he := (FinPlace.mem_placesOver _ _).mp hv
    exact ⟨⟨v, by simp [he, hr]⟩, he⟩

variable {C : Ac} [Abel C] [Measured C] {D : Diagram C r.V r.A K.G}

private lemma stage {c b} (hr : Ready c b r bad s)
    (hv : D.Valid r.world) (hb : D.Bounded r.world (r.budget b))
    (le : L ≤ K) (hl : log (NumberField.rootDiscr L) ≤ s.R)
    {a : r.V} (ha : a.val.p = r.anchor)
    {s' : Scale} (hs : s'.Valid) (hs' : s.R ≤ s'.R) :
    Stage D r.world (GField.res le) (route r bad s' (GField.res le)) a where
  ranged := ranged r bad hs le
  toUniformLabels := uniform_res le
  ordinary _ h := hr.unram _ h.1
  weights := rfl
  logs _ _ := rfl
  frob _ _ _ := map_mul (GField.res le) _ _
  diagram := hv
  meter := meter_arith hv hb le hs.large (hr.budget.trans hs') (hr.anchor.trans hs')
    (.inl ⟨hl.trans hs', rfl⟩)
  spare := ⟨none, by simp [Request.world, Request.addr]⟩
  span := le_rfl
  anchor_ord := show (FinPlace.ratEquiv.symm a.val.p).Unram K by
    rw [ha]; exact hr.request.unram
  anchor_excluded h := h.1 (ha.symm ▸ hr.bad_anchor)
  anchor_min := by
    change 1 ≤ log a.val.p.val
    rw [ha]
    have hn : (29 : ℝ) ≤ r.anchor.val := by exact_mod_cast hr.request.large
    rw [le_log_iff_exp_le (by linarith only [hn])]
    growth [hn]
  anchor_max := by
    change log a.val.p.val ≤ s'.R
    rw [ha]
    exact hr.anchor.trans hs'


private lemma reserve (hs : s.Valid) (le : L ≤ K) :
    ∃ Z, s.R ^ 2 ≤ Z ∧ (L.d : ℝ) ≤ Z ∧ 2 * Z ≤ horizon K s.R := by
  let X := max s.R 1 + (K.d : ℝ) + |log (NumberField.rootDiscr K)|
  have hx : s.R ≤ X :=
    ((le_max_left ..).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))).trans
      (le_add_of_nonneg_right (abs_nonneg _))
  have hx2 : 2 ≤ X := le_trans (by linarith only [hs.large_1000]) hx
  have hd : (L.d : ℝ) ≤ X := by
    have hL : L.d ≤ K.d := LField.d_mono le
    apply (Nat.cast_le.mpr hL).trans
    apply le_trans _ (le_add_of_nonneg_right (abs_nonneg _))
    exact le_add_of_nonneg_left (hs.R_pos.le.trans (le_max_left ..))
  have := hs.R_pos.le
  refine ⟨X^2, by gcongr, hd.trans (by nlinarith only [hx2]), ?_⟩
  change 2 * X ^ 2 ≤ X ^ 10
  exact ((mul_le_mul_of_nonneg_right hx2 (sq_nonneg X)).trans_eq
    (pow_succ' X 2).symm).trans (pow_le_pow_right₀ (by linarith) (by decide))


private lemma far_small {Z : ℝ} (h : 2 ^ 100 ≤ Z) :
    exp (-Z / 4) * Z ^ 5 ≤ 1 := by
  growth [h]

private lemma far_valid (hs : s.Valid) {Z} (h : s.R ≤ Z) :
    Scale.Valid { s with R := Z, τ := exp (-Z / 4) } :=
  have hZ := hs.large.trans h
  have ha := exp_le_exp.mpr (neg_le_neg h)
  have hb := exp_le_exp.mpr h
  ⟨hZ, exp_le_exp.mpr (show -Z ≤ -Z / 4 by linarith only [hZ]),
    far_small hZ, ha.trans hs.H_min, hs.H_max.trans hb,
    ha.trans hs.d_min, hs.d_max.trans hb⟩


private lemma regular_any (S : Finset L.G) {Z} (h : (L.d : ℝ) ≤ Z) :
    RegularSet L Z S := by
  refine ⟨L,le_rfl,h,?_⟩
  rw [GField.res_refl]
  exact fun g g' (e : g = g') => e ▸ Iff.rfl

/-- Arithmetic parameters give a Platform for the incidence engine. -/
public theorem Ready.platform [PNT.SharpChebotarev] {b}
    (hr : Ready PNT.chebC b r bad s)
    (hv : D.Valid r.world) (hb : D.Bounded r.world (r.budget b))
    (le : L ≤ K) (hl : log (NumberField.rootDiscr L) ≤ s.R) :
    ∃ a, Platform D r.world (GField.res le) (route r bad s (GField.res le))
      a (RegularSet L s.R) := by
  obtain ⟨Z, hsq, hd, hmax⟩ := reserve hr.valid le
  have hten : 10 ≤ s.R := by linarith only [hr.valid.large_1000]
  have h : s.R ≤ Z := (by nlinarith only [hten] : s.R ≤ s.R ^ 2).trans hsq
  have hp (p : Nat.Primes) (hp : log p.val ≤ 2 * Z) : p ∈ r.primes :=
    hr.primes (mem_need.mpr (hp.trans hmax))
  obtain ⟨a, ha⟩ := anchored (hp _ (by linarith only [hr.anchor,h,hten]))
  refine ⟨a, stage hr hv hb le hl ha hr.valid le_rfl,
    weather_route r bad s le hten hr.threshold hl hr.bad_card
      (fun p h' => hp p (h'.trans (by gcongr))), ?_⟩

  let s' := { s with R := Z, τ := exp (-Z / 4) }
  refine ⟨Z, hsq, (route r bad s' (GField.res le)).active,
    stage hr hv hb le hl ha (far_valid hr.valid h) h, ?_⟩
  intro rev S _
  exact @weather_route _ _ _ _ r bad s' le (hten.trans h)
    (hr.threshold.trans h) (hl.trans h) (hr.bad_card.trans h) hp rev S (regular_any S hd)

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
