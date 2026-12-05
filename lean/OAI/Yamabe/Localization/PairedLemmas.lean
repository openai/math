module

public import Mathlib.Topology.Bases
public import Mathlib.Algebra.Group.Basic

namespace OAI

/-!
# Elementary helpers
-/

set_option autoImplicit false

namespace Yamabe.Localization.Seam.PairEstimates

open Filter Topology

/-- Replace four simultaneous limits along a filter on ℕ by simultaneous
subsequence limits. -/
public theorem subseq4 {A B C D : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D]
    [FirstCountableTopology A] [FirstCountableTopology B]
    [FirstCountableTopology C] [FirstCountableTopology D]
    {l : Filter ℕ} [l.NeBot]
    {a : ℕ → A} {b : ℕ → B} {c : ℕ → C} {d : ℕ → D}
    {a₀ b₀ c₀ d₀}
    (hl : l ≤ atTop)
    (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀))
    (hc : Tendsto c l (𝓝 c₀)) (hd : Tendsto d l (𝓝 d₀)) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      Tendsto (a ∘ f) atTop (𝓝 a₀) ∧ Tendsto (b ∘ f) atTop (𝓝 b₀) ∧
      Tendsto (c ∘ f) atTop (𝓝 c₀) ∧ Tendsto (d ∘ f) atTop (𝓝 d₀) := by
  have h := (ha.prodMk_nhds hb).prodMk_nhds (hc.prodMk_nhds hd)
  obtain ⟨f, hf, ht⟩ := (h.mapClusterPt.mono hl).tendsto_subseq
  exact ⟨f, hf, ht.fst_nhds.fst_nhds, ht.fst_nhds.snd_nhds,
    ht.snd_nhds.fst_nhds, ht.snd_nhds.snd_nhds⟩

public theorem free_back {G X : Type} [Group G]
    (act : G → X → X) (mul : ∀ a b x, act (a * b) x = act a (act b x))
    {g : G} {x : X} (free : ∀ k, act k (act g x) = act g x → k = 1) :
    ∀ k, act k x = x → k = 1 := by
  intro k hk
  have : g * k * g⁻¹ = 1 := free _ (by rw [← mul, inv_mul_cancel_right, mul, hk])
  exact mul_left_cancel (a := g) (by rw [mul_one]; exact mul_inv_eq_one.mp this)

end Yamabe.Localization.Seam.PairEstimates

end OAI
