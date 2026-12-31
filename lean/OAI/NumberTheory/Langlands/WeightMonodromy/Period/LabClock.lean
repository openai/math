module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Clock
public import OAI.NumberTheory.Langlands.LabScale.Make
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.ClockBounds
import OAI.ArithmeticGeometry.Langlands.Word.Card

/-!
# Passive macro labels and rates

Throughout period calibration, rates are normalized to 1 per first
scalar axis. This matches page-flag norms in the physical realization.
Both sides agree asymptotically, also when they use different primes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open ArithmeticGeometry.Langlands

open Filter
open scoped Topology

namespace Spread

variable (P : Spread)

/-- Log-cost per digit. -/
def tariff (b : Bool) : ℝ := P.δ * Real.log (P.sheet b).codec.base

theorem tariff_pos (b : Bool) : 0 < P.tariff b :=
  mul_pos (Nat.cast_pos.mpr Module.finrank_pos)
    (Real.log_pos (P.sheet b).codec.one_lt_base)

theorem logCard_word (b : Bool) (n : ℕ) :
    logCard (Word (P.sheet b).K n) = n * P.tariff b := by
  rw [logCard, Nat.card_eq_fintype_card, Word.card, Nat.cast_pow, mul_comm n, pow_mul,
    ← (P.sheet b).codec.base_pow_degree, Real.log_pow, Real.log_pow]
  rfl

end Spread

namespace Run

variable (r : Run)

/-- Log rate divisor. -/
def divisor (i : ℕ) : ℝ := logCard (r.First i)

theorem divisor_eq (i : ℕ) : r.divisor i = r.n i * r.P.tariff false :=
  r.P.logCard_word false _

theorem divisor_pos (i : ℕ) : 0 < r.divisor i := by
  rw [divisor_eq]
  exact mul_pos (Nat.cast_pos.mpr (r.c.n_pos (r.t_pos i))) (r.P.tariff_pos false)

/-- Labels allowed in the passive macro entropy geometry. -/
@[implicit_reducible] def scale : LabScale ℕ :=
  ⟨UFrame.omega, r.divisor, r.divisor_pos⟩

theorem divisor_top : Tendsto r.divisor UFrame.omega.f atTop := by
  rw [show r.divisor = _ from funext r.divisor_eq]
  exact (tendsto_natCast_atTop_atTop.comp
    (r.c.n_top.comp r.t_ultra)).atTop_mul_const (r.P.tariff_pos false)

theorem scale_top : Tendsto r.scale.R r.scale.U.f atTop := r.divisor_top

theorem lim_chip (b : Bool) :
    Tendsto (fun i => logCard (r.Chip i b) / r.divisor i) UFrame.omega.f (𝓝 1) := by
  cases b
  · change Tendsto (fun i => r.divisor i / r.divisor i) _ _
    simp [div_self (r.divisor_pos _).ne']
  · have h : r.c.ratio = r.P.tariff false / r.P.tariff true := by
      rw [Spread.tariff, Spread.tariff,
        mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Module.finrank_pos).ne')]
      rfl
    have h' : r.c.ratio * (r.P.tariff true / r.P.tariff false) = 1 := by
      rw [h, div_mul_div_cancel₀ (r.P.tariff_pos true).ne',
        div_self (r.P.tariff_pos false).ne']
    rw [← h']
    apply (((r.c.tendsto_ratio).comp r.t_ultra).mul_const _).congr'
    refine .of_forall fun i => ?_
    simp only [Function.comp_apply, div_mul_div_comm, divisor_eq]
    exact congrArg (· / _) (r.P.logCard_word true _).symm

private lemma log_pi {I : Type} [Fintype I] (X : I → Type)
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] :
    logCard (∀ i, X i) = ∑ i, logCard (X i) := by
  simp only [logCard, Nat.card_pi, Nat.cast_prod]
  exact Real.log_prod fun _ _ => Nat.cast_ne_zero.mpr Nat.card_pos.ne'

/-- Cost of any bundle of scalar axes. -/
theorem lim_bundle {I : Type} [Fintype I] (b : I → Bool) :
    Tendsto (fun i => logCard (∀ j, r.Chip i (b j)) / r.divisor i)
      UFrame.omega.f (𝓝 (Fintype.card I : ℝ)) := by
  simp_rw [log_pi, div_eq_mul_inv, Finset.sum_mul, ← div_eq_mul_inv]
  simpa using tendsto_finsetSum Finset.univ (fun j _ => r.lim_chip (b j))

theorem lim_page :
    Tendsto (fun i => logCard (r.Page i) / r.divisor i)
      UFrame.omega.f (𝓝 (Fintype.card r.C.I : ℝ)) := r.lim_bundle r.C.side

theorem prefix_cost (i : ℕ) :
    logCard (Word r.P.first.K (r.b i)) / r.divisor i = r.c.ε := by
  rw [div_eq_iff (r.divisor_pos i).ne', divisor_eq, ← mul_assoc]
  simpa only [← r.c.ε_mul_n (r.t i)] using r.P.logCard_word false (r.c.b (r.t i))

theorem lim_prefix :
    Tendsto (fun i => logCard (Word r.P.first.K (r.b i)) / r.divisor i)
      UFrame.omega.f (𝓝 r.c.ε) := by
  simp only [prefix_cost]
  exact tendsto_const_nhds

@[implicit_reducible] def chipReplica (b : Bool) : Replica r.scale.family :=
  r.scale.make (fun i => r.Chip i b) (LabScale.regular_of_tendsto (r.lim_chip b))

@[implicit_reducible] def pageReplica : Replica r.scale.family :=
  r.scale.make r.Page (LabScale.regular_of_tendsto r.lim_page)

@[implicit_reducible] def prefixReplica : Replica r.scale.family :=
  r.scale.make (fun i => Word r.P.first.K (r.b i)) (LabScale.regular_of_tendsto r.lim_prefix)

theorem rate_chip (b : Bool) :
    r.scale.rate (r.chipReplica b).obj.lab = 1 :=
  tendsto_nhds_unique (r.scale.tendsto_rate _) (r.lim_chip b)

theorem rate_page :
    r.scale.rate r.pageReplica.obj.lab = Fintype.card r.C.I :=
  tendsto_nhds_unique (r.scale.tendsto_rate _) r.lim_page

theorem rate_prefix :
    r.scale.rate r.prefixReplica.obj.lab = r.c.ε :=
  tendsto_nhds_unique (r.scale.tendsto_rate _) r.lim_prefix

end Run

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
