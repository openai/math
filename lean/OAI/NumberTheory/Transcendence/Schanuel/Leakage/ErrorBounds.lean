module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Numeric budget for the Leakage Cauchy bound
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open Filter
open scoped Topology

/-- Cost for amplification on low rows in one shrink step. -/
def shrinkCost (η δ : ℝ) : ℝ :=
  4 * δ * Real.sqrt (δ / η)

/-- Cost for one application of return disks.

At failure rows use deeper attenuation (at threshold `T`, with tails ≤`ζ`),
and pay to reverse that extra attenuation just at those rows.
-/
def returnCost (B T ζ τ ω : ℝ) : ℝ :=
  1000 * ζ + 4 * τ + (2 * B + 8 * T) * Real.sqrt (2 * ω)

/--
A sufficient budget:
* `η>0` target relative error/mode size parameter;
* `t`, `T` two tail thresholds;
* `B` bound for receiver loops.

The terminal tail tolerance is `η` at threshold `t`.
The other tail tolerance `ζ`, at threshold `T`, can depend on both
`η` and `t`. The tolerance `τ` on disk states (and `ω` for failure probability) can depend also on `T` and `B`.
-/
structure ErrorBudget (η t T B ζ τ ω : ℝ) : Prop where
  eta_pos : 0 < η
  t_pos : 0 < t
  T_pos : 0 < T
  B_pos : 0 < B
  zeta_pos : 0 < ζ
  tau_pos : 0 < τ
  omega_pos : 0 < ω
  budget : ∃ (n : ℕ) (δ : ℝ), 0 < n ∧ 0 < δ ∧ δ < η ∧ n * δ = 2 * t ∧
    n * shrinkCost η δ ≤ η ∧
    (n : ℝ) * returnCost B T ζ τ ω ≤ η

theorem exists_errorBudget {η t : ℝ} (hη : 0 < η) (ht : 0 < t) :
    ∃ ζ > 0, ∀ T > 0, ∀ B > 0, ∃ τ > 0, ErrorBudget η t T B ζ τ τ := by
  have d := tendsto_const_div_atTop_nhds_zero_nat (2*t)
  have conv : Tendsto (fun n : ℕ =>
      8*t * Real.sqrt ((2*t/n) / η)) atTop (𝓝 0) := by
    simpa using (d.div_const η).sqrt.const_mul (8*t)
  obtain ⟨n,hn,hδ,hcost⟩ :=
    ((eventually_gt_atTop 0).and <| (d.eventually (gt_mem_nhds hη)).and
      (conv.eventually (ge_mem_nhds hη))).exists
  let ζ := η / 2000 / n
  have hζ : 0 < ζ := by unfold ζ; positivity
  refine ⟨ζ, hζ, fun T hT B hB => ?_⟩
  let cost (τ : ℝ) := (n:ℝ) * returnCost B T ζ τ τ
  have hc : Continuous cost := by unfold cost returnCost; fun_prop
  have h0 : cost 0 < η := by
    simp [cost, returnCost, ζ]
    field_simp
    linarith
  obtain ⟨τ,hτ,hr⟩ :=
    ((show ∀ᶠ τ in 𝓝[>] (0:ℝ), 0 < τ from self_mem_nhdsWithin).and
     ((hc.tendsto 0).mono_left nhdsWithin_le_nhds |>.eventually (ge_mem_nhds h0))).exists

  refine ⟨τ,hτ,hη,ht,hT,hB,hζ,hτ,hτ,n,2*t/n,hn,by positivity,hδ,by field_simp,?_,hr⟩
  unfold shrinkCost
  rw [← mul_assoc, show (n:ℝ)*(4*(2*t/n)) = 8*t by field_simp; ring]
  exact hcost

variable {η t T B ζ τ ω : ℝ}

/-- The shrink/return argument at fixed budget, isolated as an induction
pattern. `inner s L` is the leak bound ≤ L for arrays of evaluations of the
regular kernel in an inner disk with attenuation s, and `outer` similarly
for the outer circle. -/
theorem ErrorBudget.iterate (q : ErrorBudget η t T B ζ τ ω)
    (inner outer : ℝ → ℝ → Prop)
    (terminal : outer (2*t) (1000*η))
    (step : ∀ s L, 0 ≤ s → inner s L →
      outer s (L + returnCost B T ζ τ ω))
    (shrink : ∀ s δ L, 0 ≤ s → 0 < δ → δ < η → outer (s+δ) L →
      inner s (L + shrinkCost η δ)) :
    ∃ L, inner 0 L ∧ L + returnCost B T ζ τ ω ≤ 1002*η := by
  obtain ⟨n,δ,hn,hδ,hδη,e,hsh,hrt⟩ := q.budget
  have iter (k : ℕ) (hk : 0 < k) (L : ℝ)
      (ho : outer (k*δ) L) :
      ∃ L', inner 0 L' ∧ L' + returnCost B T ζ τ ω ≤
        L + k * (shrinkCost η δ + returnCost B T ζ τ ω) := by
    induction k, hk using Nat.le_induction generalizing L with
    | base =>
      refine ⟨_, shrink 0 δ L le_rfl hδ hδη (by simpa using ho), ?_⟩
      push_cast; exact le_of_eq (by ring)
    | succ k _ ih =>
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at ho
      have h0 : 0 ≤ k * δ := by positivity
      obtain ⟨L',hi,h⟩ := ih _ (step _ _ h0 (shrink _ _ _ h0 hδ hδη ho))
      refine ⟨L',hi,h.trans ?_⟩
      push_cast; exact le_of_eq (by ring)
  obtain ⟨L,hL,h⟩ := iter n hn (1000*η) (by rwa [e])
  exact ⟨L,hL,h.trans (by rw [mul_add]; linarith only [hsh,hrt])⟩

theorem ErrorBudget.scale (q : ErrorBudget η t T B ζ τ ω) {s : ℝ} (hs : 0 < s) :
    ErrorBudget (s*η) (s*t) (s*T) (s*B) (s*ζ) (s*τ) ω := by
  obtain ⟨hp,h₁,h₂,h₃,h₄,h₅,h₆,n,δ,pn,pd,d,e,h,h'⟩ := q
  refine ⟨by positivity, by positivity, by positivity, by positivity, by positivity,
    by positivity,h₆,n,s*δ,pn,by positivity,by gcongr,?_,?_,?_⟩
  · rw [mul_left_comm (n:ℝ), e]; ring
  · apply le_trans _ (mul_le_mul_of_nonneg_left h hs.le)
    unfold shrinkCost
    rw [show (s*δ)/(s*η) = δ/η by field_simp]
    exact le_of_eq (by ring)
  · apply le_trans _ (mul_le_mul_of_nonneg_left h' hs.le)
    unfold returnCost
    exact le_of_eq (by ring)
