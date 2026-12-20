module
public import OAI.NumberTheory.ShaFiniteness.Green.Height

/-!
## Uniform height bounds

We use a filter for qualitative "bounded by constants locally, by
one at almost all finite places." In addition we keep track of
absolute sums when a sharp height estimate is required.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter Real

def Tag {K : Amb} {ι : Type*} (B : Matrix ι ι K) (b : ℝ) : Prop :=
  ∃ f : World → ℝ, WFinite f ∧ (∀ w, 0 ≤ f w) ∧ asum f ≤ b ∧
    ∀ w i j, w.v (B i j) ≤ exp (f w)

/-- Local budget. -/
structure Stamp (E : Geo) where
  w : World
  M : ℝ
  ok : E.slack w ≤ M

variable {E : Geo}

def postage (E : Geo) : Filter (Stamp E) where
  sets := {s | ∃ f : World → ℝ, WFinite f ∧ ∀ x, exp (f x.w) ≤ x.M → x ∈ s}
  univ_sets := ⟨_, .zero, fun _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro s t ⟨f,hf,h⟩ hst
    exact ⟨f,hf,fun x hx => hst (h x hx)⟩
  inter_sets := by
    rintro s t ⟨f,hf,h⟩ ⟨g,hg,k⟩
    refine ⟨_,hf.max hg, fun x hx =>
      ⟨h x ((exp_le_exp.mpr le_sup_left).trans hx), k x ((exp_le_exp.mpr le_sup_right).trans hx)⟩⟩

namespace Stamp

variable (x : Stamp E)

@[mist_rule rhs] lemma slack : E.slack x.w ≤ x.M := x.ok

lemma one : 1 ≤ x.M := by mist only

lemma pos : 0 < x.M := one_pos.trans_le x.one

def boost (n : ℕ) [NeZero n] : Stamp E :=
  ⟨x.w, x.M ^ n, x.ok.trans (le_self_pow₀ x.one (NeZero.ne _))⟩

@[simp] lemma boost_M (n) [NeZero n] : (x.boost n).M = x.M ^ n := rfl
@[simp] lemma boost_w (n) [NeZero n] : (x.boost n).w = x.w := rfl

end Stamp

namespace Postage

variable {p : Stamp E → Prop}

lemma extract (h : ∀ᶠ x in postage E, p x) :
    ∃ f, WFinite f ∧ (∀ w, E.slack w ≤ exp (f w)) ∧ ∀ x, exp (f x.w) ≤ x.M → p x := by
  obtain ⟨f,hf,h⟩ := h
  exact ⟨_,hf.max (WFinite.log_slack E),
    fun w => (log_le_iff_le_exp (by mist only)).mp le_sup_right,
    fun x hx => h x ((exp_le_exp.mpr le_sup_left).trans hx)⟩

lemma boost (n : ℕ) [NeZero n] (h : ∀ᶠ x in postage E, p (x.boost n)) :
    ∀ᶠ x in postage E, p x := by
  obtain ⟨f,hf,k,h⟩ := extract h
  refine ⟨_, hf.const_mul n, ?_⟩
  rintro ⟨w,M,ok⟩ hx
  change exp (n * f w) ≤ M at hx
  have s : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  let a := exp (log M / n)
  have ha : exp (f w) ≤ a :=
    exp_le_exp.mpr ((le_div_iff₀' s).mpr ((le_log_iff_exp_le (by mist only [ok])).mpr hx))
  have e : a ^ n = M := by
    rw [show a = _ from rfl, ← exp_nat_mul, mul_div_cancel₀ _ s.ne', exp_log (by mist only [ok])]
  simpa only [Stamp.boost,e,Set.mem_ofPred_eq] using h ⟨w,a,(k w).trans ha⟩ ha

lemma scalar (E : Geo) {z : ℂ} (hz : z ∈ alg) :
    ∀ᶠ x in postage E, x.w.v z ≤ x.M :=
  ⟨_,.log_v hz, fun _ hx => (le_exp_log _).trans hx⟩

lemma loss (E : Geo) (a : ℝ) :
    ∀ᶠ x in postage E, x.w.loss a ≤ x.M := by
  refine ⟨_,.winf (log a), ?_⟩
  rintro ⟨w,M,ok⟩ hx
  cases w with
  | inf => exact (le_exp_log a).trans hx
  | fin => exact (E.one_le_slack _).trans ok

lemma rho {P} (hp : P ∈ Algebraic E) (hne : P ≠ 0) :
    ∀ᶠ x in postage E, 1 ≤ E.rho x.w P * x.M := by
  apply boost 2
  refine ⟨_,(WFinite.log_green hp).neg, ?_⟩
  intro x hx
  change exp (-log (green E x.w P)) ≤ _ at hx
  rw [exp_neg, green, ite_eq_right hne, exp_log (E.delta_pos _ hne)] at hx
  change 1 ≤ E.rho x.w P * x.M ^ 2
  mist only [hx,hne]

/-- Extract a uniform cost constant for *all* the bounds produced at once. -/
lemma tag {K : Amb} (h : ∀ᶠ x in postage E, p x) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {ι : Type*} (B : Matrix ι ι K) (n : ℕ),
      (∀ x, p x → ∀ i j, x.w.v (B i j) ≤ x.M ^ n) → Tag B (n * c) := by
  obtain ⟨f,hf,k,h⟩ := extract h
  have hn w : 0 ≤ f w := one_le_exp_iff.mp ((E.one_le_slack w).trans (k w))
  refine ⟨asum f,asum_nonneg hf hn,fun B n hB =>
    ⟨_,hf.const_mul n,fun w => mul_nonneg (Nat.cast_nonneg _) (hn w), (asum_const_mul _ _).le, ?_⟩⟩
  intro w i j
  rw [exp_nat_mul]
  exact hB ⟨w,_,k w⟩ (h _ le_rfl) i j

end Postage
end OAI.NumberTheory.ShaFiniteness.Jets
