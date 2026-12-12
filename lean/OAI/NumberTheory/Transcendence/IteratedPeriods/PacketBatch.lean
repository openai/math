module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.ApproximationScale
public import OAI.NumberTheory.Transcendence.Schanuel.Places.ProductFormula

/-!
# Batches of Galois-return packets

For a sequence of centers with subpower height, the packets consist of
embeddings whose returns approach a point and commute with auxiliary
coordinates. Fine batches satisfy an exponential estimate for this return.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Filter
open scoped Topology
open Schanuel.Places

variable {ι ν : Type}

/-- A batch of packets at scale `s`, returning near `x` from centers
`b`. `good` is a requested law condition (clients later have to show
this is `Adjustable`). `η−1` controls the packet probability.
Convergence (`tends`, `returns`) and heights are all at scale `s`. -/
structure PacketBatch (s : ApproximationScale ℕ) (x : ι → ℂ) (aux : (ι → ℂ) → ν → ℂ)
    (η : ℝ) (good : Law → Prop) (J : Type) where
  b : ℕ → ι → ℂ
  μ : ℕ → Law
  packet : ℕ → J → Set Arch
  ok : ∀ n, good (μ n)
  mass : ∀ᶠ n in s.u, ∀ j, (s.k n : ℝ)^(η - 1) ≤ (μ n).mass (packet n j)
  small_b (i : ι) : s.Subpower (fun n => (μ n).h (b n i))
  small_aux (i : ν) : s.Subpower (fun n => (μ n).h (aux (b n) i))
  commute : ∀ᶠ n in s.u, ∀ j, ∀ σ ∈ packet n j, σ ∘ aux (b n) = aux (σ ∘ b n)
  tends : Tendsto b s.u (𝓝 x)
  returns {V} : V ∈ 𝓝 x → ∀ᶠ n in s.u, ∀ j, ∀ σ ∈ packet n j, (σ ∘ b n) ∈ V

namespace PacketBatch

variable {s : ApproximationScale ℕ} {x : ι → ℂ} {aux : (ι → ℂ) → ν → ℂ}
    {η : ℝ} {good : Law → Prop} {J : Type}

/-- Centers and all returns are very close uniformly. -/
def Fine [Fintype ι] (B : PacketBatch s x aux η good J) : Prop :=
  ∀ C : ℝ, 0 < C → ∀ᶠ n in s.u, dist (B.b n) x ≤ Real.exp (-C * s.k n) ∧
    ∀ j, ∀ σ ∈ B.packet n j, dist (σ ∘ B.b n) x ≤ Real.exp (-C * s.k n)

end PacketBatch

end OAI.NumberTheory.Transcendence.IteratedPeriods
