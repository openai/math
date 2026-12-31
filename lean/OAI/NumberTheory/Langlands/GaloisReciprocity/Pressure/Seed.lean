module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Till
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Moments
import Mathlib.Tactic.FieldSimp

/-!
# Seed pressure receipts pay internal charge
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure


open _root_.MeasureTheory ProbabilityTheory Annuli.Baseline Finset Filter
open scoped NNReal BigOperators

/-- Mesh controls for the local baseline argument. `D` includes
any tolerance entering from the annuli estimates. `ε` here is a
final spare tolerance: (tails+curvature) ≤ ε; baseline removal ≤ ε. -/
structure Mesh (R H D ε η C T : ℝ) (N : ℕ) : Prop where
  D₀ : 0 ≤ D
  ε₀ : 0 ≤ ε
  T₀ : 0 ≤ T
  N₀ : 0 < N
  tail {l} : 0 ≤ l → l ≤ C → ∀ a ∈ Set.Icc (T/2) (5*T/2),
    ∀ v : ℝ≥0, (v:ℝ) ≤ C → l * (a^2 + v - dropSq T a v) ≤ ε
  remove {B : Type} [Fintype B] {μ χ} {cost : Width B → ℝ} :
    Laws (3*T) μ χ cost → (∑ i, χ i) ≤ H → (∀ i, Close C η (μ i)) →
    (∀ a ∈ Set.Icc (T/2) (5*T/2), cost (seed (3*T) a) ≤ D + ε) →
    ∀ f, Clip f R η →
    𝔼 k ∈ range N, cost (target f (Annuli.Baseline.shift T N k)) ≤ D + 2 * ε

theorem Mesh.ready (hb : Claim) {R H D ε : ℝ}
    (hr : 0 < R) (hh : 0 ≤ H) (hd : 0 ≤ D) (he : 0 < ε) :
    ∃ η, 0 < η ∧ ∀ C : ℝ, 0 < C →
    ∀ᶠ T in atTop, ∀ᶠ N in atTop, Mesh R H D ε η C T N := by

  obtain ⟨η,hη,h⟩ := hb R H (D+ε) ε hr hh (by positivity) he
  refine ⟨η,hη, fun C hc => ?_⟩
  filter_upwards [h C hc.le, eventually_ge_atTop 0, eventually_drop C (div_pos he hc)]
    with T ht ht₀ hdrop
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (T/η))]
    with N hn hw
  have nn : 0 < (N:ℝ) := by positivity
  have ratio : T/N ≤ η := (div_le_iff₀' nn).mpr ((div_le_iff₀ hη).mp hw)
  refine ⟨hd, he.le, ht₀, hn, ?_, ?_⟩
  · intro l hl hl' a ha v hv
    calc
      _ ≤ l * (ε/C) := mul_le_mul_of_nonneg_left (hdrop a ha v hv) hl
      _ ≤ C * (ε/C) := mul_le_mul_of_nonneg_right hl' (div_pos he hc).le
      _ = ε := mul_div_cancel₀ _ hc.ne'
  · intro B _ _ _ _ h₁ h₂ h₃ h₄ f hf
    rw [expect_eq_sum_div_card, card_range, div_le_iff₀' nn, two_mul, ← add_assoc]
    exact ht N hn ratio B _ _ _ h₁ h₂ h₃ h₄ f hf.mono.measurable hf.le hf.approx

variable {I B X Y : Type} [Fintype I]
  [CompleteLattice X] [Ranked X] [CompleteLattice Y] [Ranked Y]

lemma sum_hit_le (x y : I → Y) :
    (∑ i, rk (x i ⊓ y i)) ≤ waste x + rk (⨆ i, y i) := by
  classical
  have h := marginal_le y x (fun i => gap (x i) (y i)) fun i =>
    single_le_sum (fun _ _ => gap_nonneg ..) (mem_filter.mpr ⟨mem_univ i,rfl⟩)
  simp only [gap, sum_sub_distrib] at h
  unfold waste
  linear_combination h

namespace Till

variable (t : Till I B X Y)

/-- Cost normalizations: contact row δ per root;
U area unit (rank times vertical unit),
n root count, w window depth, ρ band curvature. -/
def charge (n U w ρ δ : ℝ) :=
  t.cost (δ/(2*n)) (w/(n*U*ρ))

lemma charge_formula {n U ρ : ℝ} (hn : n ≠ 0) (hU : U ≠ 0) (hr : ρ ≠ 0)
    (w δ : ℝ) (u : Width B) :
    n*U*ρ * t.charge n U w ρ δ u =
      U*ρ * δ/2 * (∑ i, t.moment u (t.bundle i)) - w * waste (t.cell u) := by
  unfold charge cost
  field_simp

variable [Fintype B]

structure Paid (H D ε η C T n U w ρ δ l : ℝ) (v : ℝ≥0) : Prop where
  count : (Fintype.card I : ℝ) = n
  n_pos : 0 < n
  unit : 0 < U
  depth : 0 < w
  rho : 1 ≤ ρ
  row : 0 ≤ δ
  curve : (ρ - 1) * δ * (3*T)^2 ≤ ε
  rate : 0 ≤ l
  rate_le : l ≤ C
  variance : (v:ℝ) ≤ C
  rules : ∃ χ : B → ℝ, Laws (3*T) t.law χ (t.charge n U w ρ δ) ∧ ∑ b, χ b ≤ H
  close b : Close C η (t.law b)
  raw b : MeasurePreserving (fun s => s.2.1) (t.law b) (gaussianReal 0 1)
  seedLaw b : MeasurePreserving (fun s => s.2.2) (t.law b) (gaussianReal 0 v)
  /-- Ink disbursement: intersection rewards at Y-seed.
  To be supplied by top pressure estimate and root area. -/
  ink : ∀ a ∈ Set.Icc (T/2) (5*T/2), ∃ x : I → Y,
    w * rk (⨆ i, x i) ≤ n * U * (l * (a^2 + v)/2 + D) ∧
    ∀ i, U * ((l+δ)/2 * dropSq T a v) ≤ w * rk (t.cell (seed (3*T) a) i ⊓ x i)

variable {t} {H D ε η C T n U w ρ δ l R : ℝ} {v : ℝ≥0} {N : ℕ}

namespace Paid

variable (h : t.Paid H D ε η C T n U w ρ δ l v)
include h

lemma moment_seed (ht : 0 ≤ T) (a : ℝ) (b) :
    t.moment (seed (3*T) a) b = dropSq T a v :=
  ((drop_avg ht a v).comp (h.seedLaw b)).eqn

lemma rho_pos : 0 < ρ := zero_lt_one.trans_le h.rho

lemma scale_pos : 0 < n*U*ρ :=
  mul_pos (mul_pos h.n_pos h.unit) h.rho_pos

lemma seed_upper (m : Mesh R H D ε η C T N) (a : ℝ) (ha : a ∈ Set.Icc (T/2) (5*T/2)) :
    t.charge n U w ρ δ (seed (3*T) a) ≤ D + ε := by
  obtain ⟨x,e,f⟩ := h.ink a ha
  have reward :
      n * (U * ((l+δ)/2 * dropSq T a v)) ≤ w * (waste (t.cell (seed (3*T) a)) + rk (⨆ i, x i)) := by
    have h₁ := sum_le_sum (s := univ) (fun i _ => f i)
    rw [sum_const, card_univ, nsmul_eq_mul, h.count, ← mul_sum] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_left (sum_hit_le ..) h.depth.le)
  have ub : dropSq T a v ≤ (3*T)^2 :=
    (drop_avg m.T₀ a v).le (Avg.const _) fun _ => pow_le_pow_left₀
      (drop_range m.T₀ ..).1 (drop_range m.T₀ ..).2 _
  have curve := (mul_le_mul_of_nonneg_left ub
    (mul_nonneg (sub_nonneg.mpr h.rho) h.row)).trans h.curve
  have tail := m.tail h.rate h.rate_le a ha v h.variance
  apply le_of_mul_le_mul_left _ h.scale_pos
  rw [t.charge_formula h.n_pos.ne' h.unit.ne' h.rho_pos.ne']
  simp_rw [h.moment_seed m.T₀, sum_const, card_univ, nsmul_eq_mul, h.count]
  have hn := mul_nonneg h.n_pos.le h.unit.le
  linear_combination reward + e +
    mul_le_mul_of_nonneg_left (add_le_add curve tail) hn / 2 +
    mul_le_mul_of_nonneg_right h.rho (mul_nonneg hn (add_nonneg m.D₀ m.ε₀))

lemma moment_target {f} (hf : Clip f R η) (θ : ℝ) (b) :
    t.moment (target f θ) b = θ^2 + m2 f :=
  (((hf.watt 1).square θ).comp (h.raw b)).eqn

theorem internal (m : Mesh R H D ε η C T N) {f} (hf : Clip f R η) :
    𝔼 k ∈ range N, (n*U*ρ*δ * Annuli.Baseline.shift T N k ^ 2 -
      2 * (w * waste (t.cell (target f (Annuli.Baseline.shift T N k))))) ≤
        n*U*ρ * (2*(D + 2*ε) - δ * m2 f) := by
  obtain ⟨_,laws,hχ⟩ := h.rules
  have a := m.remove laws hχ h.close (h.seed_upper m) f hf
  have e (θ : ℝ) :
      n*U*ρ*δ * θ^2 - 2 * (w * waste (t.cell (target f θ))) =
      n*U*ρ * (2 * t.charge n U w ρ δ (target f θ) - δ * m2 f) := by
    have e := t.charge_formula h.n_pos.ne' h.unit.ne' h.rho_pos.ne' w δ (target f θ)
    simp_rw [h.moment_target hf, sum_const, card_univ, nsmul_eq_mul, h.count] at e
    linear_combination -2 * e
  simp_rw [e]
  rw [← mul_expect, expect_sub_distrib, expect_const ⟨0, mem_range.mpr m.N₀⟩,
    ← mul_expect]
  exact mul_le_mul_of_nonneg_left (sub_le_sub
    (mul_le_mul_of_nonneg_left a (by norm_num)) le_rfl) h.scale_pos.le

end Paid
end Till

namespace Till

open scoped Classical

variable (t : Till I B X Y) (n : ℝ) (d : I → I → ℝ)

/-- Bundle-vs-rest coefficient. -/
def χ (b : B) := (∑ i with t.bundle i = b, ∑ j with t.bundle j ≠ b, d i j)/(2*n)

/-- Scalar waste vs contact matrix. -/
structure Matches (U w ρ δ Q : ℝ) : Prop where
  n_pos : 0 < n
  unit : 0 < U
  rho : 0 < ρ
  depth : 0 < w
  sym i j : d i j = d j i
  nn i j : 0 ≤ d i j
  sum i : ∑ j, d i j = δ
  scalar (f : I → ℝ) : (∀ i, f i ∈ Set.Icc 0 Q) →
    2 * (w * waste (fun i => t.slot i (f i))) =
    U * ρ * ∑ i, ∑ j, d i j * f i * f j

namespace Matches

variable {t n d} {U w ρ δ Q : ℝ} (h : t.Matches n d U w ρ δ Q)
include h

lemma χ_nonneg (b : B) : 0 ≤ t.χ n d b :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => h.nn ..)
    (mul_nonneg (by norm_num) h.n_pos.le)

lemma χ_le [Fintype B] (H : ℝ) (hn : (Fintype.card I : ℝ) = n)
    (hout : ∀ i, ∑ j with t.bundle j ≠ t.bundle i, d i j ≤ 2 * H) :
    (∑ b, t.χ n d b) ≤ H := by
  unfold χ
  rw [← sum_div, div_le_iff₀ (mul_pos (by norm_num) h.n_pos)]
  simp_rw [sum_filter]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true, ← sum_filter]
  have le := sum_le_sum (s := univ) (fun i _ => hout i)
  rw [sum_const, card_univ, nsmul_eq_mul, hn] at le
  exact le.trans_eq (by ring)

lemma formula (f : I → ℝ) (hf : ∀ i, f i ∈ Set.Icc 0 Q) (z : ℝ) :
    t.scalar (δ/(2*n)) (w/(n*U*ρ)) f =
      (∑ i, ∑ j, d i j * (f i - z) * (f i - f j))/(2*n) := by
  have sub : (∑ i, ∑ j, d i j * z * f j) = ∑ i, ∑ j, d i j * z * f i := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [h.sym]
  have diag : ∑ i, ∑ j, d i j * f i * f i = δ * ∑ i, f i ^ 2 := by
    simp_rw [← sum_mul, h.sum, mul_assoc, ← pow_two, ← mul_sum]
  have hu := h.unit
  have hr := h.rho
  have hn := h.n_pos
  unfold Till.scalar
  simp_rw [mul_sub, sub_mul, sum_sub_distrib]
  rw [diag, sub, sub_sub_sub_cancel_right]
  field_simp
  linear_combination -(h.scalar f hf)

lemma constant (z) (hz : z ∈ Set.Icc 0 Q) :
    t.scalar (δ/(2*n)) (w/(n*U*ρ)) (fun _ => z) = 0 := by
  rw [h.formula _ (fun _ => hz) z]; simp


lemma single (f : B → ℝ) (b : B) (z : ℝ)
    (hf : ∀ j, f j ∈ Set.Icc 0 Q) (ho : ∀ j, j ≠ b → f j = z) :
    t.scalar (δ/(2*n)) (w/(n*U*ρ)) (f ∘ t.bundle) =
      t.χ n d b * (f b - z)^2 := by
  rw [h.formula (f ∘ t.bundle) (fun _ => hf _) z, χ, div_mul_eq_mul_div]
  congr 1
  simp_rw [Function.comp_apply, sum_mul, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · refine sum_congr rfl fun j _ => ?_
    by_cases hj : t.bundle j = b
    · simp [hi,hj]
    · rw [hi, ho _ hj, ite_eq_left hj]; ring
  · simp [ho _ hi]

end Matches
end Till
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
