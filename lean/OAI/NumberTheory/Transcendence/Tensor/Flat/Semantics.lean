module

public import OAI.NumberTheory.Transcendence.Tensor.Flat.Defs

/-!
# Supplement on the price dictionary

All our uses of flat prices refer to nonempty finite formats.
In addition to Laws we record some elementary consequences to
facilitate reading as literally ordinary flat prices, as in EP.

In particular:
* Every layout is truly a product layout. More precisely, each
  finite site set containing its support admits a product
  presentation.
* In **any** such presentation of source and target on the same
  nonempty finite site set, pure means simple (including zero),
  and Res means restriction by site matrices.
* Spectral direct sum holds also for heterogeneous formats.
* `FTP` is equivalently tested against a single maximum over the
  prices (the supremum even happens to be attained).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open scoped Classical
open SensorTwo

/-- A product presentation of a layout, i.e., bus coordinates indexed
by sites detect exactly the layout relations on a set containing
its support. -/
structure Presentation {X : Type} (L : Layout Plane X) (s : Finset Plane) where
  leg : s → Type
  finite : ∀ i, Finite (leg i)
  sub : L.supp ⊆ s
  e : X ≃ ∀ i, leg i
  test (i : s) (x y : X) : L.rel i x y ↔ e x i = e y i

/-- Zero extension along an index embedding. -/
def padded {X Y : Type} (e : X ↪ Y) (T : X → ℂ) : Y → ℂ :=
  Function.extend e T 0

class Semantics : Prop where
  support {X : Type} [Finite X] (L : Layout Plane X) : L.supp.Finite
  present {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (s : Finset Plane) :
    L.supp ⊆ s → Nonempty (Presentation L s)
  simple {s : Finset Plane} (hs : s.Nonempty) {X : Type} [Nonempty X]
    {L : Layout Plane X} (a : Presentation L s) (T : X → ℂ) :
    L.Pure T ↔ ∃ f : ∀ i, a.leg i → ℂ, ∀ x, T x = ∏ i, f i (a.e x i)
  restrict {s : Finset Plane} (hs : s.Nonempty)
    {X Y : Type} [Fintype X] [Nonempty X] [Nonempty Y]
    {L : Layout Plane X} {M : Layout Plane Y}
    (a : Presentation L s) (b : Presentation M s) (T : X → ℂ) (U : Y → ℂ) :
    L.Res T M U ↔ ∃ f : ∀ i, a.leg i → b.leg i → ℂ,
      ∀ y, U y = ∑ x, T x * ∏ i, f i (a.e x i) (b.e y i)
  pos (v : FlatTest) {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X)
    (T : X → ℂ) : T ≠ 0 → 0 < v.ρ L T
  mul (v : FlatTest)
    {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    (L : Layout Plane X) (M : Layout Plane Y) (T U) :
    v.ρ (L.prod M) (tmul T U) = v.ρ L T * v.ρ M U
  /-- Compatibility under index identification, even zero padding. -/
  padded_eq (v : FlatTest)
    {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    (L : Layout Plane X) (M : Layout Plane Y) (e : X ↪ Y) (he : L.Local M e)
    (T : X → ℂ) :
    v.ρ M (padded e T) = v.ρ L T
  /-- Direct sum in any prescribed disjoint blocks. -/
  heterogeneous (v : FlatTest) (s : Finset Plane) (hs : 2 ≤ s.card)
    {Y : Type} [Finite Y] [Nonempty Y]
    {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (L : ∀ i, Layout Plane (X i)) (M : Layout Plane Y)
    (hM : M.supp ⊆ s) (T : ∀ i, X i → ℂ)
    (e : ∀ i, X i ↪ Y)
    (he : ∀ i, (L i).Local M (e i))
    (hd : ∀ a ∈ s, ∀ i j x y, M.rel a (e i x) (e j y) → i = j) :
    v.ρ M (∑ i, padded (e i) (T i)) ^ (width s)⁻¹ =
      ∑ i, v.ρ (L i) (T i) ^ (width s)⁻¹
  maximum {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (T : X → ℂ) :
    ∃ v : FlatTest, ∀ w : FlatTest, w.ρ L T ≤ v.ρ L T

end OAI.NumberTheory.Transcendence.Tensor.Flat
