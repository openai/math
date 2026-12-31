module

public import OAI.NumberTheory.Langlands.WireSys.Fees.Fee
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Tariffs

Fees measured at a variable price scale (parameterized by a real
logarithm). With increasing scale, fees decrease at most exponentially,
and decrease to zero.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys
open Filter Topology

variable {C : Ac} [Tensor C]

structure Tariff (S : WireSys C) where
  fees : ℝ → S.Fees
  anti {X} (x : S.pred X) : Antitone fun t ↦ (fees t).fee x
  temper {X} (x : S.pred X) : Monotone fun t ↦ Real.exp t * (fees t).fee x
  decay {X} (x : S.pred X) : Tendsto (fun t ↦ (fees t).fee x) atTop (𝓝 0)

namespace Tariff

variable {S T : WireSys C} {X : C} (P : S.Tariff)

lemma temper' (s t : ℝ) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ {X} (x : S.pred X),
      (P.fees s).fee x ≤ k * (P.fees t).fee x := by
  rcases le_total t s with h | h
  · exact ⟨1, zero_le_one, fun x ↦ by simpa using P.anti x h⟩
  · refine ⟨_, div_nonneg (Real.exp_pos t).le (Real.exp_pos s).le, fun x ↦ ?_⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact P.temper x h

lemma zero (s : ℝ) {t} {x : S.pred X} (h : (P.fees t).fee x = 0) :
    (P.fees s).fee x = 0 := by
  obtain ⟨k, _, hk⟩ := P.temper' s t
  exact le_antisymm (by simpa [h] using hk x) ((P.fees s).fee.nonneg _)

/-- Restrict along a subsystem embedding. -/
def pull (f : T.Emb S) : T.Tariff where
  fees t := (P.fees t).pull f
  anti x := P.anti (f x)
  temper x := P.temper (f x)
  decay x := P.decay (f x)

lemma pull_fee (f : T.Emb S) (x : T.pred X) (t) :
    ((P.pull f).fees t).fee x = (P.fees t).fee (f x) := rfl

variable {ι : Type*}

/-- Asymptotic clearness. -/
def Free (l : Filter ι) {X : ι → C} (x : ∀ i, S.pred (X i)) : Prop :=
  Tendsto (fun i ↦ (P.fees 0).fee (x i)) l (𝓝 0)

/-- Bounded-cost approximability. -/
def Tight (l : Filter ι) {X : ι → C} (x : ∀ i, S.pred (X i)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t, ∀ᶠ i in l, (P.fees t).fee (x i) ≤ ε

lemma tight_const (l : Filter ι) (x : S.pred X) :
    P.Tight l (fun _ ↦ x) := by
  intro ε hε
  obtain ⟨t, ht⟩ := ((P.decay x).eventually_le_const hε).exists
  exact ⟨t, .of_forall fun _ ↦ ht⟩

variable {P} {X : ι → C} {x : ∀ i, S.pred (X i)} {l : Filter ι}

lemma free_of_tendsto {t}
    (h : Tendsto (fun i ↦ (P.fees t).fee (x i)) l (𝓝 0))
    (s : ℝ) : Tendsto (fun i ↦ (P.fees s).fee (x i)) l (𝓝 0) := by
  obtain ⟨k, _, hk⟩ := P.temper' s t
  exact squeeze_zero (fun _ ↦ (P.fees s).fee.nonneg _) (fun _ ↦ hk _)
    (by simpa using h.const_mul k)

lemma Free.tendsto (h : P.Free l x) (s : ℝ) :
    Tendsto (fun i ↦ (P.fees s).fee (x i)) l (𝓝 0) :=
  free_of_tendsto h s

lemma Free.tight (h : P.Free l x) : P.Tight l x :=
  fun _ hε ↦ ⟨0, (h.tendsto 0).eventually_le_const hε⟩

lemma Tight.eventually (h : P.Tight l x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ᶠ i in l, (P.fees t).fee (x i) ≤ ε := by
  obtain ⟨a, ha⟩ := h ε hε
  filter_upwards [eventually_ge_atTop a] with t ht
  exact ha.mono fun i hi ↦ (P.anti _ ht).trans hi

lemma Tight.tendsto {b : ι → ℝ} (h : P.Tight l x)
    (hb : Tendsto b l atTop) :
    Tendsto (fun i ↦ (P.fees (b i)).fee (x i)) l (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · exact fun _ hε ↦ .of_forall fun i ↦ hε.trans_le ((P.fees _).fee.nonneg _)
  intro ε hε
  obtain ⟨a, ha⟩ := h (ε/2) (half_pos hε)
  filter_upwards [ha, hb.eventually (eventually_ge_atTop a)] with i hi hb
  exact ((P.anti _ hb).trans hi).trans_lt (half_lt_self hε)

end Tariff
end OAI.NumberTheory.Langlands.WireSys
