module

public import OAI.NumberTheory.ShaFiniteness.Adelic.Sections
import OAI.NumberTheory.ShaFiniteness.Adelic.Entropy

/-!
# The entropy estimate for the switch spanning lemma

Adapts the pigeonhole step of `ShaFiniteness.Seed.Sparse` (there used on an elliptic curve).
Here the local measurements will be jet coefficients rather than point samples.
-/

open OAI.NumberTheory.RankCircuits Real Module OAI.NumberTheory.ShaFiniteness

namespace SAV.Span

variable {X : Type*}

/--
Obtain a nonzero section satisfying local congruence conditions.
Hypotheses:
* positive dimensional space `D` of sections
* small spanning family `S` (defined over `K` and integral with archimedean log-budget `B`)
* local measurements `φ`, defined over the completion and bounded in the p-adic norm.

Then the archimedean log-budget need only be increased by
`(level * (#measurements) / dim + 1) * log p + log dim`
plus a ground-field overhead, to obtain a nonzero small section
on which all measurements are divisible by `p^level`.

Section norms here use arbitrary placewise nonnegative weights.
-/
public lemma entropy {ι : Type*} [Fintype ι] {p : Nat.Primes} {level : ℕ}
    {D : Submodule ℂ (X → ℂ)} [FiniteDimensional ℂ D] (hD : 0 < finrank ℂ D)
    {K : Amb} [NumberField K] {act : AutC → X → X} {B B' : ℝ}
    {wf : ∀ {q}, Pad q → X → ℝ} {wi : AutC → X → ℝ}
    (hwf : ∀ {q} (e : Pad q) x, 0 ≤ wf e x)
    (hwi : ∀ e x, 0 ≤ wi e x)
    {S : Set (X → ℂ)} (hs : Submodule.span ℂ S = D)
    (hsc : ∀ f ∈ S, Covariant act K f)
    (hsf : ∀ f ∈ S, ∀ {q} (e : Pad q) x, ‖e (f x)‖ * wf e x ≤ 1)
    (hsi : ∀ f ∈ S, ∀ e : AutC, ∀ x, ‖e (f x)‖ * wi e x ≤ exp B)
    (φ : Pad p → ι → D →ₗ[ℂ] ℂ)
    (hφc : ∀ (e : Pad p) i (f : D), Covariant act K f.val → φ e i f ∈ K ⊔ padQ e)
    (hφf : ∀ (e : Pad p) i (f : D), (∀ x, ‖e (f.val x)‖ * wf e x ≤ 1) → ‖e (φ e i f)‖ ≤ 1)
    (hb : B + ((level : ℝ) * Fintype.card ι / finrank ℂ D + 1) * log p.val +
      log (finrank ℂ D) + 2 * adelicCost K ≤ B') :
    ∃ f : D, f.val ≠ 0 ∧ Covariant act K f.val ∧
      (∀ {q} (e : Pad q) x, ‖e (f.val x)‖ * wf e x ≤ 1) ∧
      (∀ e : AutC, ∀ x, ‖e (f.val x)‖ * wi e x ≤ exp B') ∧
      (∀ (e : Pad p) i, IsRep K e → ‖e (φ e i f)‖ ≤ (p.val : ℝ)⁻¹ ^ level) := by
  let n := finrank ℂ D
  let ratio := (level : ℝ) * Fintype.card ι / n
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr hD
  let m := ⌊ratio⌋₊ + 1
  have hr : 0 ≤ ratio := by unfold ratio; positivity
  have hm : level * Fintype.card ι < m * Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    have : ratio < m := by simpa [m] using Nat.lt_floor_add_one ratio
    exact_mod_cast (div_lt_iff₀ hn).mp this
  obtain ⟨basis, hbas⟩ := subspace_basis_subset D hs
  let vec (a : Fin n → K) := basis.equivFun.symm (fun j => (a j : ℂ))
  have cov (a) : Covariant act K (vec a).val :=
    (covariant_iff basis (fun j => hsc _ (hbas j)) _).mpr (fun j => (a j).property)
  have integral (a : Fin n → K) {q} (e : Pad q) (ha : ∀ j, ‖e (a j)‖ ≤ 1) (x) :
      ‖e ((vec a).val x)‖ * wf e x ≤ 1 := by
    rw [show (1 : ℝ) = 1 * 1 from (one_mul _).symm]
    exact basis_bound_fin e basis _ x (hwf ..) zero_le_one zero_le_one
      (fun j => hsf _ (hbas j) e x) ha
  obtain ⟨a, ha, ha_cost, ha_loc⟩ := local_samples K level m
    (fun a i e => φ e i (vec a))
    (fun a b i e => by
      have : vec (a-b) = vec a - vec b := map_sub basis.equivFun.symm _ _
      rw [this, map_sub])
    (fun a i e _ => hφc e i _ (cov a))
    (fun a i e _ h => hφf e i _ (integral a e h)) hm
  refine ⟨vec a, ?_, cov a, ?_, ?_, fun e i => ha_loc i e⟩
  · intro hz
    have : (fun j => (a j : ℂ)) = 0 :=
      basis.equivFun.symm.injective (by rw [map_zero]; exact Subtype.ext hz)
    exact ha (funext fun j => Subtype.ext (congrFun this j))
  · intro q e x
    apply integral
    intro j
    have := ha_cost j (.fin ⟨_, padRes K e⟩)
    rw [Divisor.arch_fin, exp_zero] at this
    exact this
  · intro e x
    let H := (m : ℝ) * log p.val + (adelicCost K + 1) + log (finrank ℚ K) + log 2
    refine (basis_bound_arch e basis _ x (hwi ..) (exp_pos H).le
      (fun j => hsi _ (hbas j) e x)
      (fun j => ha_cost j (.arch (e.toRingHom.comp K.val.toRingHom)))).trans ?_
    rw [Fintype.card_fin, ← exp_add, ← exp_log hn, ← exp_add]
    apply exp_le_exp.mpr
    have hk : log (finrank ℚ K) + 1 + log 2 ≤ adelicCost K := by
      have hk0 : 0 ≤ log (finrank ℚ K) :=
        log_nonneg (by exact_mod_cast (finrank_pos (R := ℚ) (M := K)))
      unfold adelicCost
      nlinarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num), rdLog_nonneg K]
    have hm' : (m : ℝ) * log p.val ≤ (ratio + 1) * log p.val := by
      have hp : (1 : ℝ) ≤ p.val := by exact_mod_cast p.property.one_lt.le
      exact mul_le_mul_of_nonneg_right
        (by simpa [m] using Nat.floor_le hr) (log_nonneg hp)
    unfold H
    unfold ratio n at hm'
    linarith

/-- The entropy formula's budget is linear in the ultimate degree `L`.
Here `g` is dimension, `e` projective degree, `E` a Hilbert function comparison constant,
`a` bounds `L/d` where `d` is the initial polynomial degree used, and `B` is the archimedean
rate for spanning in the absence of marking. -/
public lemma entropy_cost (g : ℕ) {e E a B : ℝ}
    (he : 0 ≤ e) (hE : 0 < E) (ha : 0 ≤ a) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {d L m rank P cost : ℝ}, 1 ≤ d → d ≤ L → L ≤ a * d →
      d^g ≤ E * rank → rank ≤ E * d^g →
      P * (m/L)^(g+1) ≤ 2 → P ≤ L → cost ≤ L →
      B * d + (m*e * (2 * (m*e)^g) / rank + 1) * P + log rank + 2 * cost ≤ C * L := by
  let T := 4 * e^(g+1) * a^g * E
  have hT : 0 ≤ T := by unfold T; positivity
  refine ⟨B + T + E + g + 3, by positivity, ?_⟩
  intro d L m rank P cost hd hdL hLd low high volume hP hcost
  have hdp : 0 < d := by positivity
  have hL1 : 1 ≤ L := hd.trans hdL
  have hL : 0 < L := by positivity
  have hr : 0 < rank := pos_of_mul_pos_right ((pow_pos hdp g).trans_le low) hE.le
  have logbound : log rank ≤ E*L + g*L := calc
    _ ≤ log (E * d^g) := log_le_log hr high
    _ = log E + g * log d := by rw [log_mul hE.ne' (pow_ne_zero _ hdp.ne'), log_pow]
    _ ≤ _ := add_le_add ((log_le_self hE.le).trans (le_mul_of_one_le_right hE.le hL1))
      (mul_le_mul_of_nonneg_left ((log_le_self hdp.le).trans hdL) (by positivity))
  have count : m*e * (2 * (m*e)^g) / rank * P ≤ T * L := by
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos hL _)] at volume
    rw [div_mul_eq_mul_div, div_le_iff₀ hr]
    calc
      _ = (2 * e^(g+1)) * (P * m^(g+1)) := by ring
      _ ≤ (2 * e^(g+1)) * (2 * L^(g+1)) := by gcongr
      _ = (4 * e^(g+1)) * L^g * L := by ring
      _ ≤ (4 * e^(g+1)) * (a * d)^g * L := by gcongr
      _ ≤ (4 * e^(g+1)) * (a^g * (E * rank)) * L := by rw [mul_pow a]; gcongr
      _ = _ := by unfold T; ring
  linarith only [logbound, count, mul_le_mul_of_nonneg_left hdL hB, hP, hcost]

end SAV.Span
