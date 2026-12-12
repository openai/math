module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.BoundOptimization
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.RowOperations

/-!
# Finite row-test estimates

For fixed radii and a fixed step size, derive expected shortfall bounds
for Laurent rows from tensor-product additivity and bounds for single
rows. The comparison applies separately at the archimedean and p-adic
places with the same target volume. Rescaling by the dimension budget
absorbs the logarithmic step-size loss.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling

open OAI.NumberTheory.Transcendence.Schanuel Places Filter Topology Real Classical

variable {Ω Z : Type*} {p : ExpectationSpace Ω}

def loss (t g d e c : ℝ) : ℝ :=
  3 * (t*c) + 4*g + t^2/g * log d + 100 * (2*e + t)

def gapCost (t g N d c : ℝ) : ℝ :=
  t*c + 4*g*(log d - log N) + t^2/g*log d

/-- Side-neutral data for the finite estimate.
`fee` is the reference (cold) per-dimension fee; `warm` the thermal
per-dimension fee; `total` the thermal **total** volume. -/
structure RowCostModel (J : Type) [Fintype J] (μ : Law) (t : ℝ) (p : ExpectationSpace Ω) (Z : Type*) where
  fee {X : Type} [Fintype X] (r : Row J X) (h : ℝ) : ℝ
  warm {X : Type} [Fintype X] (r : Row J X) (h : ℝ) (x : Ω) (y : Z) : ℝ
  total {X : Type} [Fintype X] (r : Row J X) (x : Ω) (y : Z) : ℝ
  empty {X : Type} [Fintype X] [IsEmpty X] (r : Row J X) (x y) : total r x y = 0
  tpos : 0 < t
  anti {X : Type} [Fintype X] [Nonempty X] (r : Row J X) : Antitone (fee r)
  bdd {X : Type} [Fintype X] [Nonempty X] (r : Row J X) : BddBelow (Set.range (fee r))
  fee_prod {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (r : Row J X) (s : Row J Y) (h) :
    fee (r.prod s) h = fee r h + fee s h
  warm_prod {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (r : Row J X) (s : Row J Y) (h x y) :
    warm (r.prod s) h x y = warm r h x y + warm s h x y
  marginal {B : Place → ℝ} :
    Light B → (∀ v, 0 ≤ B v) → p.mean (fun x => B (p.loc x)) ≤ μ.mean B
  upper {X : Type} [Fintype X] [Nonempty X] (r : Row J X) (h x y)
    {a : ℝ} (ha : 0 ≤ a) (hpay : Laurent.Pays (p.loc x) a r.mat) :
    warm r h x y ≤ fee r h + t*a
  lower {X : Type} [Fintype X] [Nonempty X] {r : Row J X} {d e c g}
    (hr : r.Valid μ d e c) (hg : 0 < g) (h : ℝ)
    {f : Ω → ℝ} (hf : p.LogBounded f) (hw : ∀ x y, warm r h x y ≤ f x) :
    2 * fee r (h+2*g) - fee r h - gapCost t g (Fintype.card X) d c ≤ p.mean f
  total_le {X : Type} [Fintype X] [Nonempty X] (r : Row J X) (h x y) :
    total r x y ≤ Fintype.card X * warm r h x y
  uniform {X : Type} [Fintype X] [Nonempty X] {r : Row J X} {d e c}
    (hr : r.Valid μ d e c) :
    ∃ B : Ω → ℝ, p.LogBounded B ∧ (∀ x, 0 ≤ B x) ∧ ∀ K, 0 < K →
      ∀ᶠ h in atTop, ∀ x y, B x ≤ K →
        Fintype.card X * warm r h x y ≤ total r x y + 100*d*(e+r.portLayout.rad+t)

namespace RowCostModel
variable {J : Type} [Fintype J] {μ : Law} {t : ℝ} (m : RowCostModel J μ t p Z)
  {X : Type} [Fintype X] {d e c g : ℝ}

/-- Cold volume, total. -/
def target (r : Row J X) : ℝ :=
  Fintype.card X * ⨅ h, m.fee r h

lemma target_le [Nonempty X] (r : Row J X) (h : ℝ) :
    m.target r ≤ Fintype.card X * m.fee r h :=
  mul_le_mul_of_nonneg_left (ciInf_le (m.bdd r) h) (Nat.cast_nonneg _)

lemma tendsto_fee [Nonempty X] (r : Row J X) :
    Tendsto (m.fee r) atTop (𝓝 (⨅ h, m.fee r h)) :=
  tendsto_atTop_ciInf (m.anti r) (m.bdd r)

lemma tendsto_target [Nonempty X] (r : Row J X) :
    Tendsto (fun h => Fintype.card X * m.fee r h) atTop (𝓝 (m.target r)) :=
  (m.tendsto_fee r).const_mul _

def gap (r : Row J X) (g d c h : ℝ) : ℝ :=
  2 * (m.fee r h - m.fee r (h+2*g)) + gapCost t g (Fintype.card X) d c

/-- Expected shortfall per dimension for a single row. -/
def offers (hg : 0 < g) (h : ℝ) : BoundOffers p Z where
  offers f a :=
    ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (r : Row J X) (d e c : ℝ),
      r.Valid μ d e c ∧
      f = (fun x y => m.fee r h - m.warm r h x y) ∧ a = m.gap r g d c h
  add hf hf' := by
    obtain ⟨X, _, _, r, d, e, c, hr, rfl, rfl⟩ := hf
    obtain ⟨Y, _, _, s, d', e', c', hs, rfl, rfl⟩ := hf'
    refine ⟨_, _, inferInstance, _, _, _, _, hr.prod hs, ?_, ?_⟩
    · funext x y
      rw [m.fee_prod, m.warm_prod]
      ring
    · have hX : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hY : 0 < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      unfold gap gapCost
      rw [m.fee_prod, m.fee_prod, Fintype.card_prod, Nat.cast_mul,
        Real.log_mul (hX.trans_le hr.card).ne' (hY.trans_le hs.card).ne',
        Real.log_mul hX.ne' hY.ne']
      ring
  sound hf := by
    obtain ⟨X, _, _, r, d, e, c, hr, rfl, rfl⟩ := hf
    intro l hl hle
    have low := m.lower hr hg h ((p.logBounded_const (m.fee r h)).sub hl)
      (fun x y => by linarith only [hle x y])
    rw [mean_sub, p.const_mean] at low
    unfold gap
    linarith only [low]

variable [Nonempty Z]

/-- Expected bounds for joint row tests. -/
def bounds (hg : 0 < g) : ExpectedBounds p Z :=
  (ExpectedBounds.settle (fun h => (m.offers hg h).bounds)).cone

/-- Cost of total shortfall, using that dimension is a natural number. -/
lemma bound_of_offer [Nonempty X] {r : Row J X} (hr : r.Valid μ d e c)
    (hg : 0 < g) (h) :
    (m.offers hg h).bounds.bound
      (fun x y => Fintype.card X * m.fee r h - Fintype.card X * m.warm r h x y)
      (Fintype.card X * m.gap r g d c h) := by
  simp only [← mul_sub]
  exact ExpectedBounds.mul_nat _ ((m.offers hg h).bound_of_offer
    ⟨_, _, inferInstance, _, _, _, _, hr, rfl, rfl⟩) _

omit [Nonempty Z] in
private lemma upper_scaled [Nonempty X] {r : Row J X} (hr : r.Valid μ d e c) :
    ∃ A : Ω → ℝ, p.LogBounded A ∧ (∀ x, 0 ≤ A x) ∧ p.mean A ≤ d * (t*c) ∧
      ∀ h x y, Fintype.card X * m.warm r h x y ≤
        Fintype.card X * m.fee r h + A x := by
  obtain ⟨B, hb, hnn, hc, hp⟩ := hr.paid
  have ht := m.tpos.le
  have hd := zero_le_one.trans hr.one
  refine ⟨_, ((hb.comp p.loc).const_mul t).const_mul d,
    fun _ => mul_nonneg hd (mul_nonneg ht (hnn _)), ?_, ?_⟩
  · rw [mean_const_mul, mean_const_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((m.marginal hb hnn).trans hc) ht) hd
  · intro h x y
    apply (mul_le_mul_of_nonneg_left (m.upper r h x y (hnn _) (hp _)) (Nat.cast_nonneg _)).trans
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hr.card (mul_nonneg ht (hnn _)))

private lemma absorb {N M R : ℝ} (ht : 0 < t) (hg : 0 < g) (hd : 1 ≤ d)
    (hN : 0 < N) (hx : N ≤ d) (hc : 0 ≤ c) (hR : R ≤ e)
    (hM : M ≤ d * (t*c)) :
    N * gapCost t g N d c + 2 * M + 100*d*(e+R+t) ≤ d * loss t g d e c := by
  have hd0 := hN.trans_le hx
  have hlog : N * (log d - log N) ≤ d := by
    rw [← le_div_iff₀' hN, ← Real.log_div hd0.ne' hN.ne']
    exact Real.log_le_self (div_nonneg hd0.le hN.le)
  have := Real.log_nonneg hd
  unfold gapCost loss
  linear_combination 4*g*hlog + (t*c + t^2/g*log d)*hx + 2*hM + 100*d*hR

private lemma deviation {r : Row J X} (hr : r.Valid μ d e c)
    (hg : 0 < g) {M : ℝ} (hm : 0 ≤ M) :
    (ExpectedBounds.settle (fun h => (m.offers hg h).bounds)).bound
      (fun x y => min M |m.total r x y - m.target r|) (d * loss t g d e c) := by
  have ht := m.tpos
  have hd := zero_lt_one.trans_le hr.one
  have hr0 := r.portLayout.rad_nonneg
  have he := hr.e0
  have hc := hr.c0
  have := Real.log_nonneg hr.one
  cases isEmpty_or_nonempty X
  · refine ExpectedBounds.mono _ (ExpectedBounds.const _ 0) (fun x y => ?_) (by unfold loss; positivity)
    simp [target, m.empty]
  · obtain ⟨A, ha, ha0, hp, hu⟩ := m.upper_scaled hr
    obtain ⟨B, hb, hb0, unif⟩ := m.uniform hr
    have hg' : Tendsto (m.gap r g d c) atTop (𝓝 (gapCost t g (Fintype.card X) d c)) := by
      unfold gap
      simpa only [Function.comp_apply, id_eq, sub_self, mul_zero, zero_add] using
        (((m.tendsto_fee r).sub ((m.tendsto_fee r).comp
          (tendsto_atTop_add_const_right _ (2*g) tendsto_id))).const_mul
          (2:ℝ)).add_const (gapCost t g (Fintype.card X) d c)
    refine ExpectedBounds.mono _ (ExpectedBounds.truncate _ _ _ (m.tendsto_target r) (m.target_le r)
      _ (m.total r) (m.total_le r) A B ha hb ha0 hb0 hu _ _ (hg'.const_mul _)
      (m.bound_of_offer hr hg) ?_ unif hm) (fun _ _ => le_rfl)
      (absorb ht hg hr.one (Nat.cast_pos.mpr Fintype.card_pos) hr.card hc hr.rad hp)
    positivity

/-- Bound the probability that a row test exceeds the tolerance. -/
lemma hasFailureBound {r : Row J X} (hr : r.Valid μ d e c) (hg : 0 < g)
    {ε : ℝ} (hε : 0 < ε) :
    (m.bounds hg).HasFailureBound (fun x y => |m.total r x y - m.target r| ≤ ε * d)
      (loss t g d e c / ε) := by
  have hd := zero_lt_one.trans_le hr.one
  have hm := mul_pos hε hd
  refine ExpectedBounds.HasFailureBound.mono (ExpectedBounds.hasFailureBound_abs_sub_le _ _ hm (m.deviation hr hg hm.le)) ?_
  rw [mul_comm d, mul_div_mul_right _ _ hd.ne']

end RowCostModel
end OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling
