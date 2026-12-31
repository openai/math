module

public import OAI.NumberTheory.Langlands.Tensor.Gates.Bounded

/-!
# A strong blocked modular comparison

Add-on for closer correspondence to P1. The modular preorder
we used for the adelic comparison proof was defined in terms of unblocked
comparisons, with no constraint on partitioning. Here we give a stronger
formulation that allows realizing P1's blocked witnesses.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Modular.Grid

variable {K : Type} [Field K]

variable {α β X : Type}

/-- Approximate simulation of `t`:
* terms from a palette `P`, with scalar coefficients costing ≤ b bits,
* overhead r (log term count),
* errors of cost ≤ d (as in `Modular`, typically negative cost). -/
def Make (P : Set (α → K)) (t : α → K) (b r d : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (v : ι → α → K) (z : ι → K),
    (∀ i, v i ∈ P) ∧ (∀ i, Bits (z i) b) ∧ Fits ι r ∧
    ∀ a, Error (t a - ∑ i, z i * v i a) d

/-- Palette: apply Boolean gates to supply u. -/
def atoms (A : Format X α) (B : Format X β) (u : β → K) : Set (α → K) :=
  {v | ∃ g : Gates B A K, g.Boolean ∧ v = g.apply u}

/-- Product palette. -/
def grid {ι : Type} {γ : ι → Type} (P : ∀ i, Set (γ i → K)) :
    Set ((∀ i, γ i) → K) :=
  {v | ∃ f : ∀ i, γ i → K, (∀ i, f i ∈ P i) ∧ v = tpi f}

/-- Strong comparison on representatives. Use on full arrays, integral
`t, u`.

For every c, ε positive there are a bit rate b and minimum size N so
that for every partition into blocks of sizes ≥ N (encoded by the finite
family of sizes) we can simulate with the requested accuracy and overhead
rates, using Boolean gates on individual blocks, **without** having to
combine any blocks. The block palette consists of the results of such
a restriction of that many copies of u.

Thus to recover blocked witnesses with bounded block sizes one can just
coarsen any partition of bounded part sizes to one with every size
≥ N but still bounded (large total size). -/
def Strong (A : Format X α) (t : α → K) (B : Format X β) (u : β → K) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε → ∃ (b : ℝ) (N : ℕ), 0 < b ∧
    ∀ (ι : Type) [Fintype ι] [Nonempty ι] (n : ι → ℕ), (∀ i, N ≤ n i) →
      let m : ℝ := ∑ i, (n i : ℝ)
      Make (grid fun i => atoms (A.pow (n i)) (B.pow (n i)) (tpow u (n i)))
        (tpi fun i => tpow t (n i)) (b*m) (ε*m) (-c*m)

end OAI.NumberTheory.Langlands.Tensor.Modular.Grid
