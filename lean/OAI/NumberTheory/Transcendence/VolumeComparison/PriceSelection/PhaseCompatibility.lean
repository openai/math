module

public import OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.PrescribedPhase

/-!
# Generic phase compatibility

At p (*p-adic Schanuel* §8). Any lists and order of coordinates.
Omission, refinement and sharing.
In conjunction with Wellspring (supply for any choices).

TR statement.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection

open Filter Topology OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

public structure Facsimile : Prop where
  /-- Recursive meaning of the limit. -/
  pop (f : ℕ → Ultrafilter ℕ) (n : ℕ) (V : (Fin (n+1) → ℕ) → ℝ)
    (K : Set ℝ) (hK : IsCompact K) (h : ∀ a, V a ∈ K) (x : ℝ) :
    Tendsto V (cascade f (n+1)) (𝓝 x) →
      ∃ W, Tendsto W (cascade f n) (𝓝 x) ∧ (∀ a, W a ∈ K) ∧
        ∀ a, Tendsto (fun b => V (Fin.snoc a b)) (f n) (𝓝 (W a))
  endgame (f : ℕ → Ultrafilter ℕ) : cascade f 0 = pure Fin.elim0

  /-- In one master pool, omitting any variables. -/
  select {p : ℕ} [Fact p.Prime] [PadicSchanuel.LocalWeights.HasFullValueGroup] (g : Fountain p)
    {n : ℕ} (e : Fin n → ℕ) (he : StrictMono e)
    (f : ℕ → Ultrafilter ℕ) (h : ∀ i : Fin n, f i = g.marg (e i)) :
    g.ultra.map (fun a i => g.slot (e i) a) = cascade f n

  /-- Residue-distinctness after powering: partition into finitely many colors. -/
  colors {p : ℕ} [Fact p.Prime] (s : Spur p) (n : ℕ+) :
    ∃ (C : Type) (_ : Finite C) (color : ℕ → C),
      (∃ c, ∀ᶠ i in s.marg, color i = c) ∧
      Pairwise (fun i j => color i = color j →
        ‖s.seq i ^ n.val - s.seq j ^ n.val‖ = 1)

  /-- The phase at a coarser mesh is also literally generic. -/
  project {p : ℕ} [Fact p.Prime] [PadicSchanuel.LocalWeights.HasFullValueGroup] (g : Fountain p) (i : ℕ) (n : ℕ+) :
    ∃ s : Spur p, s.marg = g.marg i ∧
      (∀ᶠ b in s.marg, s.seq b = g.seq i b ^ n.val) ∧
      (∀ᶠ a in g.ultra, s.seq (g.slot i a) = g.seq i (g.slot i a) ^ n.val) ∧
      g.deluge.R (g.phase i ^ n.val) (s.seq ∘ g.slot i)

  /-- Common mesh for any finite list. -/
  multiple (d : Finset ℕ+) : ∃ N : ℕ+, ∀ e ∈ d, ∃ n : ℕ+, N.val = e.val * n.val

end OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection
