module

public import OAI.NumberTheory.Langlands.RestrictedProduct.Topology
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Products with cofinite triviality
-/

public section

open Filter Set Topology

namespace OAI.NumberTheory.Langlands.RestrictedProduct
open _root_.RestrictedProduct

variable {ι M : Type*} [CommMonoid M] [TopologicalSpace M]

@[to_additive]
theorem continuous_tprod_of_locally_finite [ContinuousMul M]
    {X : Type*} [TopologicalSpace X] {f : ι → X → M} (hc : ∀ i, Continuous (f i))
    (hl : ∀ x : X, ∀ᶠ p : X × ι in 𝓝 x ×ˢ cofinite, f p.2 p.1 = 1) :
    Continuous fun x => ∏' i, f i x := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨U, hU, s, hs, h⟩ := mem_prod_iff.mp (hl x)
  have hf : sᶜ.Finite := hs
  refine (continuous_finsetProd hf.toFinset (fun i _ => hc i)).continuousAt.congr_of_eventuallyEq ?_
  filter_upwards [hU] with y hy
  exact tprod_eq_prod fun i hi => h (a := (y,i)) ⟨hy, by simpa using hi⟩

variable {R : ι → Type*} {A : (i : ι) → Set (R i)}

@[to_additive]
theorem multipliable {f : (i : ι) → R i → M} (hf : ∀ᶠ i in cofinite, ∀ y ∈ A i, f i y = 1)
    (x : Πʳ i, [R i, A i]) : Multipliable fun i => f i (x i) := by
  apply multipliable_of_hasFiniteMulSupport
  suffices ∀ᶠ i in cofinite, f i (x i) = 1 from this
  filter_upwards [hf, x.eventually] with _ h hx using h _ hx

@[to_additive]
theorem continuous_tprod [ContinuousMul M] [∀ i, TopologicalSpace (R i)]
    (hA : ∀ i, IsOpen (A i)) {f : (i : ι) → R i → M}
    (hc : ∀ i, Continuous (f i)) (hf : ∀ᶠ i in cofinite, ∀ y ∈ A i, f i y = 1) :
    Continuous fun x : Πʳ i, [R i, A i] => ∏' i, f i (x i) := by
  apply continuous_tprod_of_locally_finite (fun i => (hc i).comp (continuous_eval i))
  intro x
  filter_upwards [tendsto_snd.eventually hf, eventually_nhds_prod hA x] with _ h hx using h _ hx

end OAI.NumberTheory.Langlands.RestrictedProduct
