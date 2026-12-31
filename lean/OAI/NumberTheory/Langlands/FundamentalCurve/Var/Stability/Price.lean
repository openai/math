module

public import OAI.NumberTheory.Langlands.CutTilt
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Relative prices of regular cuts and a backward sweep
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stability

variable {L N : Type}

open scoped NNReal

/-- A semistable degree on a sublattice of regular cuts, relatively u.s.c.
(even when not closed after extending by `-∞`).
-/
structure Price (L : Type) [CompleteLattice L] [Ranked L] [CutOK L]
    [MetricSpace L] [RankMetric L] where
  R : L → Prop
  d : L → ℝ
  bot : R ⊥
  top : R ⊤
  inf {x y} : R x → R y → R (x ⊓ y)
  sup {x y} : R x → R y → R (x ⊔ y)
  semistable {x} : R x → d x ≤ 0
  origin : d ⊥ = 0
  total : d ⊤ = 0
  supermod {x y} : R x → R y → d x + d y ≤ d (x ⊔ y) + d (x ⊓ y)
  usc : UpperSemicontinuousOn d {x | R x}

namespace Price

section Bonus
variable [CompleteLattice L] [Ranked L] [CutOK L]

omit [CutOK L] in
lemma bonus_bound (J : CutTilt L) : ∃ c, ∀ x, J.bonus x ≤ c * rk x := by
  induction J with
  | nil => exact ⟨0,by simp⟩
  | cons p J ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨p.1+c,fun x => ?_⟩
    rw [add_mul, CutTilt.bonus_cons]
    exact add_le_add (mul_le_mul_of_nonneg_left (rk_mono inf_le_left) p.1.2) (hc x)

omit [CutOK L] in
open scoped RankMetric in
lemma continuous_bonus [MetricSpace L] [RankMetric L] (J : CutTilt L) :
    Continuous J.bonus := by
  induction J with
  | nil => rw [funext CutTilt.bonus_nil]; exact continuous_const
  | cons p J ih =>
    rw [funext (CutTilt.bonus_cons J p)]
    exact (continuous_const.mul (continuous_rk.comp (continuous_id.inf continuous_const))).add ih

lemma bonus_supermod (J : CutTilt L) (x y : L) :
    J.bonus x + J.bonus y ≤ J.bonus (x ⊔ y) + J.bonus (x ⊓ y) := by
  have h := J.degree.supermod x y
  simp only [CutTilt.degree_apply, ← EReal.coe_add] at h
  exact EReal.coe_le_coe_iff.mp h

end Bonus

variable [CompleteLattice L] [Ranked L] [CutOK L] [MetricSpace L] [RankMetric L]
variable (p : Price L) (J : CutTilt L) (t : ℝ) {x y : L}

/-- Objective and its envelope over all regular cuts. -/
def q (x : L) : ℝ := p.d x + J.bonus x - t * rk x

def g : ℝ := ⨆ x : {x // p.R x}, p.q J t x

theorem q_bound : ∃ M, ∀ x, p.R x → p.q J t x ≤ M := by
  refine ⟨J.bonus ⊤ + |t| * rk (⊤ : L),fun x hx => ?_⟩
  have : -t * rk x ≤ |t| * rk (⊤ : L) :=
    mul_le_mul (neg_le_abs t) (rk_mono le_top) (rk_nonneg _) (abs_nonneg _)
  unfold q
  linear_combination p.semistable hx + J.bonus_mono (le_top (a := x)) + this

theorem dom (hx : p.R x) : p.q J t x ≤ p.g J t := by
  refine le_ciSup (f := fun x : {x // p.R x} => p.q J t x) ?_ ⟨x,hx⟩
  obtain ⟨M,H⟩ := p.q_bound J t
  exact ⟨M,by rintro _ ⟨x,rfl⟩; exact H _ x.prop⟩

theorem g_le {u} (h : ∀ x, p.R x → p.q J t x ≤ u) : p.g J t ≤ u := by
  have : Nonempty {x // p.R x} := ⟨⊥,p.bot⟩
  exact ciSup_le fun x => h x x.prop

theorem sharp (ε : ℝ) (hε : 0 < ε) : ∃ x, p.R x ∧ p.g J t ≤ p.q J t x + ε := by
  by_contra! hc
  exact (sub_lt_self (p.g J t) hε).not_ge <|
    p.g_le J t fun x hx => le_sub_iff_add_le.mpr (hc x hx).le

theorem good : 0 ≤ p.g J t := by
  simpa [q,p.origin] using p.dom J t p.bot

theorem q_supermod (hx : p.R x) (hy : p.R y) :
    p.q J t x + p.q J t y ≤ p.q J t (x ⊔ y) + p.q J t (x ⊓ y) := by
  unfold q
  linear_combination p.supermod hx hy + bonus_supermod J x y + t * rk_sup_add_rk_inf x y

theorem q_usc : UpperSemicontinuousOn (p.q J t) {x | p.R x} := by
  unfold q
  simp only [sub_eq_add_neg]
  exact (p.usc.add (continuous_bonus J).continuousOn.upperSemicontinuousOn).add
    (continuous_const.mul continuous_rk).neg.continuousOn.upperSemicontinuousOn

theorem high : ∃ T, ∀ t ≥ T, ∀ x, p.R x → p.q J t x ≤ 0 := by
  obtain ⟨T,hT⟩ := bonus_bound J
  refine ⟨T,fun t ht x hx => ?_⟩
  unfold q
  linear_combination p.semistable hx + hT x + mul_le_mul_of_nonneg_right ht (rk_nonneg x)

theorem low (ht : t ≤ 0) (hx : p.R x) (hy : p.d y = 0) (h : x ≤ y) :
    p.q J t x ≤ p.q J t y := by
  unfold q
  rw [hy]
  exact sub_le_sub (add_le_add (p.semistable hx) (J.bonus_mono h))
    (mul_le_mul_of_nonpos_left (rk_mono h) ht)

private theorem slope (hx : p.R x) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ y, p.R y →
      p.q J t y - p.q J t x ≤ c * rdist y x + ε := by
  obtain ⟨M,hM⟩ := p.q_bound J t
  obtain ⟨δ,hδ,H⟩ := Metric.mem_nhdsWithin_iff.mp
    (p.q_usc J t x hx _ (lt_add_of_pos_right (p.q J t x) hε))
  let c := (M - p.q J t x) / δ
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr (hM _ hx)) hδ.le
  refine ⟨c,hc,fun y hy => ?_⟩
  rcases lt_or_ge (rdist y x) δ with h|h
  · have hy' : p.q J t y < p.q J t x + ε :=
      H ⟨Metric.mem_ball.mpr (by rwa [dist_eq_rdist]),hy⟩
    linarith only [hy',mul_nonneg hc (rdist_nonneg y x)]
  · have aux : M - p.q J t x ≤ c * rdist y x :=
      calc
        _ = c * δ := (div_mul_cancel₀ _ hδ.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left h hc
    linarith only [aux,hM _ hy,hε]

/-- Tilt that pins to [x,y], together with strike shift by `m`. -/
def pin (m : ℝ≥0) (x y : L) : CutTilt L :=
  (m,x) :: (m,y) :: J

theorem q_pin (m : ℝ≥0) (x y z : L) :
    p.q (pin J m x y) (t+m) z =
      p.q J t z + m * (rk (z ⊓ x) - gap z y) := by
  rw [q, q, pin, CutTilt.bonus_cons, CutTilt.bonus_cons, gap]
  ring

/-- Pin at cost arbitrarily close to supremum on constrained interval.
Proof: clamp at both endpoints. Any loss is controlled by relative
upper semicontinuity at those endpoints. -/
theorem anchor (hx : p.R x) (hy : p.R y) (hxy : x ≤ y) {u : ℝ}
    (hu : ∀ z, p.R z → x ≤ z → z ≤ y → p.q J t z ≤ u) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℝ≥0, p.g (pin J m x y) (t+m) ≤ u + m * rk x + ε := by
  obtain ⟨c,hc,Hc⟩ := p.slope J t hx (half_pos hε)
  obtain ⟨d,hd,Hd⟩ := p.slope J t hy (half_pos hε)
  refine ⟨⟨c + d,add_nonneg hc hd⟩,p.g_le _ _ (fun z hz => ?_)⟩
  have H₀ := p.q_supermod J t hz hx
  have H₁ := p.q_supermod J t (p.sup hz hx) hy
  have H₂ := Hc _ (p.inf hz hx)
  have H₃ := Hd _ (p.sup (p.sup hz hx) hy)
  have H₄ := hu _ (p.inf (p.sup hz hx) hy) (le_inf le_sup_right hxy) inf_le_right
  have e : z ⊔ x ⊔ y = z ⊔ y := by rw [sup_assoc,sup_eq_right.mpr hxy]
  rw [e] at H₁ H₃
  rw [rdist_of_le inf_le_right] at H₂
  rw [rdist_comm,rdist_of_le le_sup_right,← gap_eq] at H₃
  have H₅ := rk_mono (inf_le_right (a := z) (b := x))
  erw [q_pin]
  change _ + (c + d) * _ ≤ _ + (c + d) * _ + _
  linear_combination H₀ + H₁ + H₂ + H₃ + H₄ + d * H₅ + c * gap_nonneg z y

end Price
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stability

/-! ## Sweep -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stability

variable {L N : Type}
lemma small_error {x y : ℝ} (c : ℝ) (h : ∀ ε : ℝ, 0 < ε → x ≤ y + c * ε) : x ≤ y := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨ε,hε,hε'⟩ := exists_pos_mul_lt hδ c
  exact (h ε hε).trans (by gcongr)

private lemma backward {P : ℝ → Prop} {h : ℝ} (hh : 0 < h)
    (step : ∀ t, P (t + h) → P t) (start : ∃ T, ∀ t ≥ T, P t) : ∀ t, P t := by
  intro t
  obtain ⟨T,H⟩ := start
  obtain ⟨n,hn⟩ := exists_nat_gt ((T - t) / h)
  have : P (t + n*h) := by
    apply H
    linarith only [(div_lt_iff₀ hh).mp hn]
  clear hn
  induction n with
  | zero => simpa using this
  | succ n ih =>
    apply ih
    apply step
    simpa [add_mul, add_assoc] using this

/-- Backward sweep. The desired conclusion compares each `Q` to the envelope of `q`.
We know the comparison at large strike (with zero between). At any strike,
we can clamp a `Q` against an approximately optimal `q`, lowering rank
until it's within the desired rank ratio (and paying the approximation error).
Hence we can propagate the comparison with one tick lag. Let the tick shrink. -/
theorem sweep (R : L → Prop) (S : N → Prop)
    (q : ℝ → L → ℝ) (Q : ℝ → N → ℝ) (r : L → ℝ) (s : N → ℝ)
    (g : ℝ → ℝ) (D B : ℝ) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (aff : ∀ t h x, q (t - h) x = q t x + h * r x)
    (Aff : ∀ t h y, Q (t + h) y = Q t y - h * s y)
    (upper : ∃ U, ∀ x, r x ≤ U)
    (start : ∃ T, ∀ t ≥ T, ∀ y, S y → Q t y ≤ 0)
    (dom : ∀ t x, R x → q t x ≤ g t)
    (sharp : ∀ t ε : ℝ, 0 < ε → ∃ x, R x ∧ g t ≤ q t x + ε)
    (good : ∀ t, 0 ≤ g t)
    (clamp : ∀ t x, R x → ∀ y, S y → ∃ z, S z ∧ s z ≤ D * r x ∧
      Q t y ≤ Q t z + B * (g t - q t x)) :
    ∀ t y, S y → Q t y ≤ D * g t := by
  have lag (h : ℝ) (hh : 0 < h) : ∀ t y, S y → Q t y ≤ D * g (t - h) := by
    refine backward hh ?_ ?_
    · intro t IH y hy
      refine small_error (D+B) ?_
      intro ε hε
      obtain ⟨x,hx,hx'⟩ := sharp t ε hε
      obtain ⟨z,hz,rkz,bound⟩ := clamp t x hx y hy
      have ht := IH z hz
      rw [Aff, add_sub_cancel_right] at ht
      have ht' := dom (t - h) x hx
      rw [aff] at ht'
      linear_combination bound + ht + D * ht' + h * rkz + (D + B) * hx'
    · obtain ⟨T,H⟩ := start
      exact ⟨T,fun t ht y hy => (H t ht y hy).trans (mul_nonneg hD (good _))⟩
  obtain ⟨U,hU⟩ := upper
  intro t y hy
  refine small_error (D*(U+1)) ?_
  intro h hh
  obtain ⟨x,hx,hx'⟩ := sharp (t - h) h hh
  rw [aff] at hx'
  linear_combination lag h hh t y hy + D * hx' + D * dom t x hx + D * h * hU x

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stability
