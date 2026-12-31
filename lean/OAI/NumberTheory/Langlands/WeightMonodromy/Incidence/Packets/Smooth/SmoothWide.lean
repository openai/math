module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Packets.Smooth.Plan
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Packets.Wide
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Implementing the smooth geometry

The near scale with modest horizontal-to-vertical ratio allows
a square at the top dyadic node, and tiny bounds at all descendants.
Replicating width pays for a sharp far graph on any leaf.

We give the recipe, verify the numerical requirements of the Plan,
and realize the recipe including normalization.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Packets.Smooth

open Real Zoom

variable {K K₀ : GField}

structure Gap (η μ T s R : ℝ) : Prop extends Wide T s R where
  slack : s ≤ T ^ (0.7 : ℝ)
  lower : s ≤ η * T
  upper : η * T ≤ T / 16
  μ_pos : 0 < μ
  μ_small : μ + 4 ≤ s / 10

structure Recipe (le : K₀ ≤ K) (η μ T s : ℝ)
    (reg : Finset K.G → Prop) (p : Plan K K₀) : Prop
    extends Gap η μ T s p.base.R, Framed le p.base.R reg where
  -- Scale and normalization
  step : exp (T/2-s/4) ≤ p.copies
  step' : (p.copies : ℝ) ≤ exp (T/2-s/4+1)
  k : (p.k : ℝ) + 1 ≤ p.base.R
  short : (2 ^ p.k : ℝ)⁻¹ ≤ exp (-(η*T))
  short' : exp (-(η*T)-1) ≤ (2 ^ p.k : ℝ)⁻¹
  d_pos : 0 < p.base.d
  ratio : p.base.H = p.base.d * exp (s/4)
  norm : p.copies * p.base.H * (p.base.d * (2 ^ p.k : ℝ)⁻¹) = 1
  near_tol : p.base.τ = exp (-s/16)
  far_tol : p.tolerance = exp (-T/2 + 3*(η*T)/2)
  -- Choices of sides
  labels : p.labels = fiber le
  J : p.J = ⟨-(η*T) - s/2 - 1, -(η*T) - s/2⟩
  F : p.F = ⟨⟨-T - (μ+4), -T + (μ+4)⟩, Finset.univ⟩
  G : p.G = ⟨⟨-T - (μ+4) - 1, -T - (μ+4)⟩, Finset.univ⟩

variable {le : K₀ ≤ K} {η μ T s : ℝ} {reg : Finset K.G → Prop} {p : Plan K K₀}

namespace Recipe

variable (h : Recipe le η μ T s reg p)
include h

lemma copies_pos : (0:ℝ) < p.copies := (exp_pos _).trans_le h.step

lemma H_pos : 0 < p.base.H := h.ratio.symm ▸ mul_pos h.d_pos (exp_pos _)

lemma far_ratio :
    p.base.d * exp (T/2) ≤ p.copies * p.base.H := by
  growth [h.ratio, h.step, h.d_pos]

lemma far_ratio' :
    p.copies * p.base.H ≤ p.base.d * exp (T/2+1) := by
  growth [h.ratio, h.step', h.d_pos, h.copies_pos]

lemma d_min : exp (-T) ≤ p.base.d := by
  growth [h.norm, h.d_pos, h.far_ratio', h.short, h.lower, h.s_le, h.thousand]

lemma d_max : p.base.d ≤ exp T := by
  growth [h.norm, h.d_pos, h.far_ratio, h.short', h.upper, h.T_one]

variable {n : ℕ} {I : Seg}

lemma cost (hn : n ≤ p.k) (hi : Node n I) :
    exp (-(η*T)-1) ≤ I.cost := by
  rw [hi.cost]
  exact h.short'.trans (by gcongr; norm_num)

lemma valid (hn : n ≤ p.k) (hi : Node n I) :
    (p.near I).Valid := by
  constructor <;> dsimp only [Plan.near]
  · exact h.radius
  · rw [h.near_tol]; exact exp_le_exp.mpr (by linarith only [h.s_le, h.thousand, h.T_le])
  · rw [h.near_tol]; exact h.small
  · growth [h.ratio, h.d_min, h.thousand, h.T_le, h.T_one]
  · growth [h.ratio, h.d_pos, h.d_max, h.s_le, h.T_le, h.T_one]
  · growth [h.d_min, h.cost hn hi, h.T_one, h.T_le, h.upper]
  · have hh : I.cost ≤ 1 := by rw [hi.cost]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    exact (mul_le_of_le_one_right h.d_pos.le hh).trans
      (h.d_max.trans (exp_le_exp.mpr (by linarith only [h.T_le, h.T_one])))

lemma tol : p.tolerance ≤ exp (-s/16) := by
  rw [h.far_tol]
  exact exp_le_exp.mpr (by linarith only [h.upper, h.s_le, h.thousand])

lemma far_valid (hi : Node p.k I) : (p.far I).Valid := by
  have v := h.valid le_rfl hi
  refine ⟨v.large, ?_, ?_, ?_, ?_, v.d_min, v.d_max⟩ <;>
    dsimp only [Plan.far, Plan.near]
  · rw [h.far_tol]
    exact exp_le_exp.mpr (by linarith only [h.lower, h.thousand, h.T_le, h.T_one])
  · exact (mul_le_mul_of_nonneg_right h.tol (pow_nonneg v.R_pos.le _)).trans h.small
  · apply le_trans _ h.far_ratio
    growth [h.d_min, h.T_le, h.T_one]
  · apply h.far_ratio'.trans
    growth [h.d_max, h.d_pos, h.T_le, h.T_one]

lemma side_good (hi : I.Pos) (i) : (p.side I i).Good :=
  ⟨hi, show (p.labels i).Nonempty by rw [h.labels]; exact fiber_nonempty ..⟩

lemma density (I i) : 1 / p.base.R ≤ (p.side I i).density := by
  rw [Plan.side, h.labels, fiber_density]
  exact one_div_le_one_div_of_le (Packets.d_pos K₀) h.degree

lemma w_le (hi : I.Pos) (i) :
    (p.side I i).lowOrd (p.near I).d ≤ p.base.d * exp (s/1000000) := by
  have gd := h.side_good hi i
  rw [Side.lowOrd]
  change p.base.d * I.cost / (I.cost * _) ≤ _
  growth [h.d_pos, hi.cost_pos, h.density I i, gd.density_pos, h.one, h.R_le]

lemma soft (hi : Node n I) (i) : (p.near I).Soft (p.side I i) := by
  refine ⟨h.side_good hi.pos i, (neg_nonpos.mpr (zero_le_one.trans h.one)).trans hi.lo,
    hi.hi_le_one.trans h.one, ?_, (h.w_le hi.pos i).trans ?_⟩
  · change exp I.span ≤ _
    apply le_trans _ h.radius
    growth unfold [Seg.span] [hi.lo, hi.hi_le_one]
  · change _ ≤ p.base.τ * p.base.H
    growth [h.ratio, h.d_pos, h.near_tol, h.thousand]

lemma root_low (i) : (p.near unitI).Low (p.side unitI i) := by
  have f := h.soft topNode i
  have v := h.valid (Nat.zero_le _) topNode
  refine ⟨f.toGood, f.lo, f.hi, f.span, ?_⟩
  set w := (p.side unitI i).lowOrd (p.near unitI).d
  change w^2 * exp unitI.hi ≤ p.base.τ * (p.base.H * (p.base.d * unitI.cost))
  rw [cost_unitI, mul_one]
  growth [h.ratio, h.near_tol, h.d_pos, topNode.hi_le_one,
    h.w_le topNode.pos i, h.thousand, f.lowOrd_pos v.d_pos]

lemma far_power :
    p.base.d * exp (3 * (η*T) / 2) ≤ p.tolerance * (p.copies * p.base.H) := by
  rw [h.far_tol]
  apply le_trans _ (mul_le_mul_of_nonneg_left h.far_ratio (exp_pos _).le)
  rw [mul_left_comm (exp _), ← exp_add]
  exact le_of_eq (by congr 2; ring)

lemma far_low (hi : Node p.k I) (i) : (p.far I).Low (p.side I i) := by
  have f := h.soft hi i
  have v := h.valid le_rfl hi
  refine ⟨f.toGood, f.lo, f.hi, f.span, ?_⟩
  change ((p.side I i).lowOrd (p.near I).d)^2 * exp I.hi ≤
    p.tolerance * (p.copies * p.base.H * (p.base.d * I.cost))
  rw [← mul_assoc p.tolerance]
  apply le_trans _ (mul_le_mul_of_nonneg_right h.far_power
    (mul_nonneg h.d_pos.le hi.pos.cost_pos.le))
  growth [h.d_pos, h.w_le hi.pos i, f.lowOrd_pos v.d_pos,
    hi.hi_le_one, h.cost le_rfl hi, h.lower, h.thousand]

lemma near_high (hn : n ≤ p.k) (hi : Node n I) (i) :
    (p.near I).High (p.side p.J i) := by
  let U := p.side p.J i
  have span : p.J.span = 1 := by rw [h.J, Seg.span]; dsimp; ring
  have hm : 1 / p.base.R ≤ U.horiz := by
    rw [Side.horiz, show U.I.span = 1 from span, one_mul]
    exact h.density ..
  have good : U.Good := h.side_good
    (Seg.span_pos.mp (span.symm ▸ zero_lt_one)) _
  have he : U.I.hi = -(η*T) - s/2 := by change p.J.hi = _; rw [h.J]
  refine ⟨good, ?_, ?_, ?_⟩
  · change -p.base.R ≤ p.J.lo
    rw [h.J]; dsimp
    linarith only [h.upper, h.s_le, h.T_le, h.T_one]
  · change U.I.hi ≤ p.base.R
    linarith only [he, h.lower, h.thousand, h.one]
  · have hl : exp (-s / 1000000) ≤ U.horiz :=
      le_trans (by growth [h.R_le, h.one]) hm
    change (p.base.H / U.horiz)^2 * exp U.I.hi ≤
      p.base.τ * (p.base.H * (p.base.d * I.cost))
    rw [he, h.near_tol, h.ratio]
    growth [hl, h.d_pos, h.cost hn hi, h.thousand]

lemma far_high (hi : Node p.k I) {l u : ℝ}
    (lo : -T - s/10 - 1 ≤ l) (span : l + 1 ≤ u) (hi' : u ≤ -T + s/10) :
    (p.far I).High (L := K.G) ⟨⟨l, u⟩, Finset.univ⟩ := by
  let U : Side K.G := ⟨⟨l, u⟩, Finset.univ⟩
  refine ⟨⟨show l < u by linarith only [span], Finset.univ_nonempty⟩,
    show -p.base.R ≤ l by linarith only [lo, h.T_le, h.s_le, h.T_one],
    show u ≤ p.base.R by linarith only [hi', h.s_le, h.T_le, h.T_one],
    ?_⟩
  have hh : 1 ≤ U.horiz := by
    rw [Side.horiz, show U.density = 1 from full_density .., mul_one]
    exact show 1 ≤ u - l by linarith only [span]
  change (p.copies * p.base.H / U.horiz)^2 * exp u ≤
    p.tolerance * (p.copies * p.base.H * (p.base.d * I.cost))
  rw [← mul_assoc p.tolerance]
  apply le_trans _ (mul_le_mul_of_nonneg_right h.far_power
    (mul_nonneg h.d_pos.le hi.pos.cost_pos.le))
  have hn : 0 < p.copies * p.base.H := mul_pos h.copies_pos h.H_pos
  growth [hh, hi', hn, h.d_pos, h.far_ratio', h.lower, h.thousand, h.cost le_rfl hi]

lemma zoom_error :
    (p.k + 1 : ℝ) * K₀.d * K₀.d * (3 * p.base.ε) ≤ rapid T / 112 := by
  rw [Scale.ε, h.near_tol]
  growth [h.k, h.degree, h.tiny, d_one K₀, h.radius]

omit h in
lemma sharp_exp : sharp η T = exp (-T/2+2*(η*T)) := by rw [sharp]; congr 1; ring

lemma ε (I) : 14 * (p.far I).ε ≤ sharp η T := by
  rw [sharp_exp]
  change 14 * (p.base.R^200 * p.tolerance) ≤ _
  rw [h.far_tol]
  growth [h.lower, h.R_le, h.one, h.thousand]

lemma ε' (I) : (p.far I).ε ≤ rapid T / 112 := by
  change p.base.R^200 * p.tolerance ≤ _
  growth [h.tiny, h.one, h.tol, h.far_tol]

lemma good (m : p.board.Modest) (mr : p.board.R = p.base.R)
    (mj : p.board.Marks p.J) (mf : p.board.Marks p.F.I) (mg : p.board.Marks p.G.I)
    (me : ends p.k ⊆ p.board.coarseCuts) :
    p.Good le η μ T reg where
  valid := h.valid
  low _ := h.soft
  root_low := h.root_low
  density := h.density
  high := h.near_high
  zoom_error := h.zoom_error
  far_valid := h.far_valid
  far_low := h.far_low
  far_F hi := by
    rw [h.F]
    apply h.far_high hi <;> linarith only [h.μ_pos, h.μ_small]
  far_G hi := by
    rw [h.G]
    apply h.far_high hi <;> linarith only [h.μ_pos, h.μ_small]
  vol {I} hi := by
    change _ * p.base.H * (p.base.d * I.cost) = _
    rw [hi.cost]; exact h.norm
  ε := h.ε
  ε' := h.ε'
  sharp_one := by
    rw [sharp_exp, exp_le_one_iff]; linarith only [h.upper, h.T_one]
  modest := m
  radius := mr
  marks hn hi := (hi.ends_le hn).trans me
  marks_J := mj
  marks_F := mf
  marks_G := mg
  regNear i := by rw [h.labels]; exact h.fiberReg i
  regF := by rw [h.F]; exact h.full
  regG := by rw [h.G]; exact h.full
  label i := by rw [h.labels]; exact fiber_label le i
  short := by rw [neg_mul]; exact h.short
  slope_high x hx := by
    rw [h.J] at hx
    change -(η*T) - s/2 - 1 ≤ x ∧ x < -(η*T) - s/2 at hx
    rw [abs_le]
    constructor <;> linarith only [hx, h.slack, h.thousand]
  slope_far x hx := by
    rw [h.F] at hx
    change -T - (μ+4) ≤ x ∧ x < -T + (μ+4) at hx
    rw [abs_le]; constructor <;> linarith only [hx]
  sight x hx t ht := by
    rw [h.F]
    rw [abs_le] at ht
    change -T - (μ+4) ≤ x-t ∧ x-t < -T + (μ+4)
    have hx0 : 0 ≤ x := hx.1
    have hx1 := hx.2.trans_le topNode.hi_le_one
    constructor <;> linarith only [hx0, hx1, ht]
  all := by rw [h.F]; exact Finset.mem_univ
  horiz := by
    rw [h.F, Side.horiz, full_density, Seg.span]; dsimp; ring
  disj := by
    rw [h.F, h.G]
    exact Set.disjoint_left.mpr fun _ a b => a.1.1.not_gt b.1.2
  μ_pos := h.μ_pos
  μ_le := by linarith only [h.μ_small, h.s_le, h.T_one]

end Recipe

variable {R : ℝ}

lemma Gap.depth (h : Gap η μ T s R) :
    ∃ k : ℕ, (k : ℝ) + 1 ≤ R ∧ (2 ^ k : ℝ)⁻¹ ≤ exp (-(η*T)) ∧
      exp (-(η*T)-1) ≤ (2 ^ k : ℝ)⁻¹ := by
  have hp : 0 ≤ η*T := by linarith only [h.lower, h.thousand]
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near (one_le_exp hp) (by norm_num : (1:ℝ) < 2)
  refine ⟨n+1, ?_, ?_, ?_⟩
  · have hlog := Real.log_le_log (by positivity) hn
    rw [Real.log_pow, Real.log_exp] at hlog
    have hl : 1 / 2 ≤ log 2 := by
      linarith only [Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n), hlog,
      h.upper, h.T_le, h.T_one]
  · rw [exp_neg]; exact (inv_le_inv₀ (by positivity) (exp_pos _)).mpr hn'.le
  · rw [show -(η*T)-1 = -(η*T+1) by ring, exp_neg]
    apply (inv_le_inv₀ (exp_pos _) (by positivity)).mpr
    rw [exp_add, pow_succ]
    exact mul_le_mul hn (by linarith only [add_one_le_exp 1])
      (by norm_num) (exp_pos _).le

lemma Gap.copies (h : Gap η μ T s R) :
    ∃ n : ℕ, exp (T/2-s/4) ≤ n ∧ (n:ℝ) ≤ exp (T/2-s/4+1) := by
  refine ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (exp_pos _).le).le.trans ?_⟩
  rw [exp_add]
  have h1 : 1 ≤ exp (T/2-s/4) := one_le_exp (by linarith only [h.s_le, h.T_one])
  nlinarith only [add_one_le_exp 1, h1]

private lemma normalize {c e f : ℝ} (hc : 0 < c) (he : 0 < e) (hf : 0 < f) :
    ∃ d : ℝ, 0 < d ∧ c * (d * e) * (d * f) = 1 := by
  have h : 0 < √(c*e*f) := by positivity
  refine ⟨1 / _, one_div_pos.mpr h, ?_⟩
  field_simp
  rw [Real.sq_sqrt (by positivity)]

theorem Gap.plan (h : Gap η μ T s R) (g : Framed le R reg) :
    ∃ p : Plan K K₀, p.base.R = R ∧ p.Good le η μ T reg := by
  obtain ⟨k, hk, short, short'⟩ := h.depth
  obtain ⟨c, hc, hc'⟩ := h.copies
  obtain ⟨d, hd, unit⟩ := normalize ((exp_pos _).trans_le hc)
    (exp_pos (s/4)) (show (0:ℝ) < (2^k)⁻¹ by positivity)
  let J : Seg := ⟨-(η*T) - s/2 - 1, -(η*T) - s/2⟩
  let F : Seg := ⟨-T - (μ+4), -T + (μ+4)⟩
  let G : Seg := ⟨-T - (μ+4) - 1, -T - (μ+4)⟩
  obtain ⟨M, m, mr, me, marks⟩ := h.board [J,F,G] (by simp)
    ((ends_count k).mono hk)
  let p : Plan K K₀ := {
    base := ⟨R, exp (-s/16), d * exp (s/4), d⟩
    k := k
    copies := c
    tolerance := exp (-T/2 + 3*(η*T)/2)
    labels := fiber le
    J := J
    F := ⟨F, Finset.univ⟩
    G := ⟨G, Finset.univ⟩
    board := M }
  have recp : Recipe le η μ T s reg p :=
    ⟨h, g, hc, hc', hk, short, short', hd, rfl, unit, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨p, rfl, recp.good m mr (marks J (by simp)) (marks F (by simp))
    (marks G (by simp)) me⟩

theorem run {C : Ac.{0}} [Abel C] [Measured C]
    {V A : Type} [Fintype V] [Fintype A] {v : Venue K V A C} {bad}
    (h : Gap η μ T s R) (g : Framed le R reg) (ha : Armed v reg bad T R) :
    ∃ X : C, len C X = 1 ∧ Nonempty (Packet le bad η μ T X) := by
  obtain ⟨p, rfl, hp⟩ := h.plan g
  exact hp.packet ha

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Packets.Smooth
