module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.RenewalWage
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Woof
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Settles

/-!
# Captioning a sample

Suppose our meal at a batch has kernels in agreement with those of row recipes,
and so too both sides have revenue with the same totals in the limit.
Then simply assembled (so no XP cut) KS-clearance across the limit is a
row property.

Used separately outside XP to avoid having to introduce an XP cut during
bare recipe transfer.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Primetime

set_option autoImplicit false

open Cuisine PIT Supply Cube Filter
open scoped Ac Topology

section
variable {I J : Type} {U : UFrame I} {W : UFrame J} {N : J → Type}
  {V : ∀ j, UFrame (N j)}
  (π : (W.bind V).Reindex U) {M : Machine I} {n : ℕ}

abbrev sample : Woof I W N := ⟨V, Tide.slice π⟩

abbrev snippet (a : Batch M.N) (j) : Batch ((sample π).machine M j).N :=
  fun k => a (Tide.slice π j k)

abbrev snipTape {a b : Batch M.N} (f : Tape M a b) (j) :
    Tape ((sample π).machine M j) (snippet π a j) (snippet π b j) :=
  fun k => f.val (Tide.slice π j k)

abbrev snipBox (B : Cuisine.Box M n) (j) : Cuisine.Box ((sample π).machine M j) n where
  obj v := snippet π (B.obj v) j
  edge v w e := snipTape π (B.edge v w e) j

variable [Serre.Available.{0}] {p : Lamps M} {Z : Type} [GeneralizedBooleanAlgebra Z]
  (r : Recipe U p Z)
  (s : ∀ j, Recipe (V j) ((sample π).lamp p j) Z)

structure Caption (q : Qty) (a : Batch M.N) : Prop where
  fits : (plank U p).ok (glow p a)
  masks (z : Z) : Tide.Settles (fun i => (p i).H) π (glow p a)
    (r.k q a z) (fun j => (s j).k q (snippet π a j) z)
  charged : ∃ (μ : Z → ℝ) (ν : J → Z → ℝ),
    Revenue (r.k q a) μ ∧
    (∀ᶠ j in W.f, (V j).CI ∧ Revenue ((s j).k q (snippet π a j)) (ν j)) ∧
    ∀ z, Tendsto (fun j => ν j z) W.f (𝓝 (μ z))

end

/-- Sampling closure for bare assembled clearance. -/
class CaptionAPI : Prop where
  honors {I J : Type} {U : UFrame I} {W : UFrame J} {N : J → Type}
    {V : ∀ j, UFrame (N j)}
    (π : (W.bind V).Reindex U) {M : Machine I} {n : ℕ}
    [Serre.Available.{0}] {p : Lamps M} {Z : Type} [GeneralizedBooleanAlgebra Z]
    (r : Recipe U p Z)
    (s : ∀ j, Recipe (V j) ((sample π).lamp p j) Z) [U.CI]
    (B : Cuisine.Box M n) (x : Vtx n → Qty) (b : Vtx n → ℚ)
    {wide : Qty → Prop} {wides : J → Qty → Prop}
    (h : ∀ v, Caption π r s (x v) (B.obj v))
    (g : ∀ᶠ j in W.f, ((s j).wage (wides j)).Honors (snipBox π B j) x b) :
    (r.wage wide).Honors B x b

export CaptionAPI (honors)

end OAI.NumberTheory.Langlands.LatticeModifications.Primetime
