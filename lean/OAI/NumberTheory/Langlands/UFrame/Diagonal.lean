module

public import OAI.NumberTheory.Langlands.UFrame.Saturation
public import Mathlib.Topology.Order.IsLUB

/-!
# Cauchy diagonalization
-/

public section

namespace OAI.NumberTheory.Langlands.UFrame

open Filter Topology

variable {I : Type*} (U : UFrame I) [U.CI]

/-- Simultaneous diagonal for countably many iterated eventual statements. -/
theorem diagonal_countable {J : Type*} (V : Filter J) [V.NeBot]
    {K : Type*} [Countable K] (P : K → J → I → Prop)
    (h : ∀ k, ∀ᶠ j in V, ∀ᶠ i in U.f, P k j i) :
    ∃ f : I → J, ∀ k, ∀ᶠ i in U.f, P k (f i) i := by
  have : Nonempty J := V.nonempty_of_neBot
  refine U.saturation (P := fun i k j => P k j i) ?_
  intro s
  have : ∀ᶠ j in V, ∀ k ∈ (s : Set K), ∀ᶠ i in U.f, P k j i :=
    (eventually_all_finite s.finite_toSet).mpr fun k _ => h k
  obtain ⟨j, hj⟩ := this.exists
  have : ∀ᶠ i in U.f, ∀ k ∈ (s : Set K), P k j i :=
    (eventually_all_finite s.finite_toSet).mpr hj
  exact this.mono fun _ hi => ⟨j, hi⟩

/-- Cauchy diagonal, stated for naked distance functions. -/
theorem cauchy_diagonal {E : Type*} [Zero E] [LinearOrder E]
    [TopologicalSpace E] [OrderTopology E] [DenselyOrdered E] [FirstCountableTopology E]
    {b : E} (hb : 0 < b)
    {X : I → Type*} (d : ∀ i, X i → X i → E) (x : ℕ → ∀ i, X i)
    (h : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ᶠ i in U.f, d i (x m i) (x n i) < ε) :
    ∃ y : ∀ i, X i, ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ᶠ i in U.f, d i (x m i) (y i) < ε := by
  obtain ⟨e, -, he, ht⟩ := exists_seq_strictAnti_tendsto' hb
  choose N hN using fun k => h (e k) (he k).1
  let P (a : ℕ × ℕ) (n : ℕ) (i : I) :=
    d i (x (max a.2 (N a.1)) i) (x n i) < e a.1
  have hh (a) : ∀ᶠ n in atTop, ∀ᶠ i in U.f, P a n i := by
    filter_upwards [eventually_ge_atTop (N a.1)] with n hn
    exact hN _ _ (le_max_right ..) _ hn
  obtain ⟨f, hf⟩ := U.diagonal_countable _ P hh
  refine ⟨fun i => x (f i) i, fun ε hε => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, e k < ε := (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨N k, fun m hm => ?_⟩
  have hh' : ∀ᶠ i in U.f, d i (x m i) (x (f i) i) < e k := by
    simpa only [P, max_eq_left hm] using hf (k,m)
  exact hh'.mono fun _ hi => hi.trans hk

end OAI.NumberTheory.Langlands.UFrame
