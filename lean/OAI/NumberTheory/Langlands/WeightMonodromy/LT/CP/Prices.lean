module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Packets
public import OAI.NumberTheory.Langlands.UFrame.Real
public import OAI.Analysis.Langlands.GrowthBasic
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Two inputs to the height recurrence

Here `w` is used for the house (not log) on good primes;
`T` is on the log-prime axis and `W` on the log-house axis.
There are two main implications, ruling out

* via the four comparisons, moderately frequent spikes (a negative power
  of `log T`) from earlier height hypotheses;
* via propagation, even much rarer spikes (an exponential)
  if slightly smaller values are sufficiently rare on a preceding interval.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.CP

open Analysis.Langlands

open Filter Real Incidence.Packets.Height

@[expose] public section

/-- A buffer width on log-house axes. -/
def room (T W : ℝ) := W / (log T)^3

def half (T W : ℝ) := W/2 - room T W

def edge (T W : ℝ) := W - 2*room T W

def margin (T : ℝ) := (log T ^ 20)⁻¹

/-- A height sample in three windows. `w` will represent the raw (not log) house. -/
structure Sample (w : FinPlace ℚ → ℝ) (T s L M D : ℝ)
    (u v : Finset (FinPlace ℚ)) : Prop where
  early (p) : |log p.q - s| ≤ 5 → w p ≤ exp L
  middle (p) : |log p.q - (T+s)/2| ≤ 5 → p ∉ v → w p ≤ exp M
  test : Test T u
  large (p) : p ∈ u → exp D ≤ w p ∧ w p ≤ exp (2*D)

/-- A putative spike sample with test mass at least the inverse-log-power margin. -/
def Spike (w : FinPlace ℚ → ℝ) (T α N : ℝ) : Prop :=
  ∃ W u v, T ≤ W ∧ W ≤ T^N ∧ margin T ≤ mass u ∧ mass v ≤ (√T)⁻¹ ∧
    Sample w T (T^α) √T (half T W) W u v

def NoSample (w : FinPlace ℚ → ℝ) : Prop :=
  ∀ α, 0 < α → α < 1 → ∀ N, ∀ᶠ T in atTop, ¬Spike w T α N

def threshold (T : ℝ) := (log T ^ 16)⁻¹

def Quiet (w : FinPlace ℚ → ℝ) (T W : ℝ) : Prop :=
  ∀ u, Test T u → (∀ p ∈ u, exp W ≤ w p) → mass u ≤ threshold T

def Strike (w : FinPlace ℚ → ℝ) (T W : ℝ) (u : Finset (FinPlace ℚ)) : Prop :=
  ∀ p ∈ u, log p.q ∈ Set.Icc (T+1) (T+1+1/T) ∧ w p ∈ Set.Icc (exp W) (exp (W+1))

def Swept (w : FinPlace ℚ → ℝ) (N c T : ℝ) : Prop :=
  ∀ W ≥ T, W ≤ T^N → Quiet w T (edge T W) → ∀ u, Strike w T W u → mass u ≤ exp (-c*T)

def Sweep (w : FinPlace ℚ → ℝ) : Prop :=
  ∀ N : ℝ, ∃ c > 0, ∀ᶠ T in atTop, Swept w N c T

end

/-! Utility for proving "eventually" by going to ultrapowers. -/

variable {I : Type} {U : UFrame I} {T : I → ℝ}

public theorem huge (ht : Tendsto T U.f atTop) : Huge (U.cls T) := by
  rw [huge_iff]
  intro n
  have : ∀ᶠ i in U.f, (n:ℝ) < T i := ht.eventually (eventually_gt_atTop _)
  growth [this]

public theorem at_top_via_huge {p : ℝ → Prop}
    (h : ∀ {U : UFrame ℕ} {T : ℕ → ℝ}, Tendsto T U.f atTop →
      (∀ᶠ i in U.f, ¬p (T i)) → False) :
    ∀ᶠ t in atTop, p t := by
  rw [eventually_atTop]
  by_contra! g
  choose T big bad using fun i : ℕ => g i
  exact h ((tendsto_atTop_mono big tendsto_natCast_atTop_atTop).mono_left UFrame.omega_le_atTop)
    (Eventually.of_forall bad)

public theorem late {p : ℝ → Prop}
    (h : ∀ {U : UFrame ℕ} {T : ℕ → ℝ}, Tendsto T U.f atTop → ∀ᶠ i in U.f, p (T i)) :
    ∀ᶠ T in atTop, p T := by
  refine at_top_via_huge fun top bad => ?_
  obtain ⟨_, b, g⟩ := (bad.and (h top)).exists
  exact b g

end OAI.NumberTheory.Langlands.WeightMonodromy.LT.CP
