module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Doorway
public import OAI.NumberTheory.Langlands.Price.HalfComplete

/-!
# Koszul marching: chain relations for readings

Interface. Compare two sets of readings for an X-paid observation in contact:

* the reading by the Y charge of an offered contact target;
* a linear functional applied to that observation's Euler function.

The difference is well-defined and sums over batches; it obeys all test
identities of good X booths. In particular no Y Lit/Quotes is needed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency.Alpha

open Pair
open scoped Ac

universe u

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {x : Hall.{u} S}

/-- Extend any discrepancy by addition over batches. -/
def total (ζ : x.ix → ℝ) (b : Batch x) : ℝ :=
  ∑ᶠ i, ζ (b.term i)

@[simp] lemma total_unit (ζ : x.ix → ℝ) (i : x.ix) : total ζ (.unit i) = ζ i := by
  change (∑ᶠ _ : Unit, ζ i) = _
  rw [finsum_unique]

/-- The batch extension satisfies test identities. -/
def Marches (ζ : x.ix → ℝ) : Prop :=
  ∀ g : Booth x.batch, g.Good → ∀ t : g.shape.Test,
    ∑ k ∈ Finset.range (g.shape.last t + 1),
      (-1 : ℝ) ^ k * total ζ (g.idx (g.shape.atTerm t k)) = 0

class ChainLaw : Prop where
  discrepancy {S : Ac.{0}} [Tensor S] [Abel S] [Measured S] [TensorMeasured S]
    {x y : Hall.{u} S} {M : Type} [GeneralizedBooleanAlgebra M] {d : Deal y x M}
    {bank : Bank S} {ψ : y.cat → ℝ} (Ω : M) (f : (x.cat → ℝ) →ₗ[ℝ] ℝ) :
    d.Plays bank → (∃ g : Booth y.batch, g.Good ∧ g.price.DirectComplete) →
    IsCharge ψ → ∃ ζ : x.ix → ℝ, Marches ζ ∧
      ∀ (b : Batch x) {v : d.batch.OfferAt b}, d.batch.Offered Ω v →
        ψ (y.cat.unpack v.tgt) - f b.atom.euler = total ζ b

end OAI.NumberTheory.Langlands.LatticeModifications.Currency.Alpha
