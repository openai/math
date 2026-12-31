module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.PlotAPI

/-!
# Strengthened plotting conclusion

In the sideways reading rule we overlap with a deal `d'`
at another hall `z`. The overlap uses atoms there.

* Original rule (`Plot.pair`): we require a good booth `e`
  at `z`, quoted, with those atoms.
* Covering rule: instead require `z.Covers`. Now to read there we
  need only some good quoted booth as usual. The `e` argument to
  `Overlap` itself can be a dummy: it is used only to witness the
  `within` clause and can have the same index set as the landing.
  Projectivity in the overlap is required only at the landing,
  as usual.

Thus under coverage one needn't quote the transferred bounded charge
at the atoms of the overlap.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

universe u v w

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {x : Hall.{u} S} {y : Hall.{v} S} {M : Type} [GeneralizedBooleanAlgebra M]

structure Deal.Plotting (d : Deal x y M) (bank : Bank S)
    (b : Booth y) (ψ : y.cat → ℝ) (Ω : M)
    (f : (x.cat → ℝ) →ₗ[ℝ] ℝ) : Prop extends Deal.Plot.{u,v,w} d bank b ψ Ω f where
  cover {z : Hall.{w} S} {d' : Deal z y M} {e g : Booth z}
    {h : Landing S} {p : Port x h} {q : Port z h}
    {χ : h.cat → ℝ} {L} :
    z.Covers → d'.Good bank → g.Good → Overlap d d' e p q →
    h.Bounded χ → Quotes bank g.station (χ ∘ q.obj) L →
    f (χ ∘ p.obj) = d'.pair g b (χ ∘ q.obj) ψ Ω

class RiseAPI : Prop where
  exists_plot {S : Ac.{0}} [Tensor S] [Abel S] [Measured S] [TensorMeasured S]
    {x : Hall.{u} S} {y : Hall.{v} S} {M : Type} [GeneralizedBooleanAlgebra M]
    {d : Deal x y M} {bank : Bank S} {b : Booth y} {ψ : y.cat → ℝ} {K} (Ω : M) :
    d.Good bank → x.Covers → b.Good → Quotes bank b.station ψ K →
    ∃ f, Deal.Plotting.{u,v,w} d bank b ψ Ω f

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
