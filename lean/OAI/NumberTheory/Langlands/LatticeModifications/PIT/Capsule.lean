module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Ceiling
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Blueprint

/-!
# Year-local grid capsules
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT


open Supply Filter

variable {N : Ac.{0}} [Tensor N]

/-- Ingredients to field one year of a grid. The footprint `foot`
can include unused tokens — it is typically a predetermined
reserve. Several modes: the annual pedestal combines **all** sparks,
but action for a mask employs just the matching sparks.

One could move such capsules many ways, e.g.
* assemble flattened sequences from component sequences,
* compare upon enlarging the inventory and relabeling slots,
* check compatibility with annual lens data using spigot matches.
A key consideration throughout is ensuring authority at the actual
refinement rate, since some backing promises are only for slow rates. -/
structure Capsule (r : Graded N Grade) (n : ℕ) (mode : Type) where
  k : ℕ
  foot : Tokens
  word : Keys (n+1) k → Tokens
  spark (j) : mode → r.Mover (word j)
  anchor : Tokens
  aux : N

variable {I D ι : Type} {M : Machine I} {i : I}

namespace Forge
variable (p : Forge M)

abbrev Box := ∀ i, Capsule (M.R i) p.n (p.net.mode i)

namespace Box

variable {p} (x : p.Box)

abbrev k (i) := (x i).k
abbrev foot (i) := (x i).foot

end Box

variable (s : Station I) (g : Guard M)

/-- Annual operating criteria. -/
structure Loaded (c : Capsule (M.R i) p.n (p.net.mode i)) : Prop where
  chip j : Chip p.x p.mark (s.K i) s.F c.foot c.k (c.word j)
  disj : Pairwise (fun j k => Disjoint (c.word j) (c.word k))
  spark j d : p.Valid g i c.k d (c.spark j d)
  anchor : c.anchor ⊆ c.foot
  anchor_disj j : Disjoint c.anchor (c.word j)
  balance : c.anchor.width = -p.blueprint.total c.k
  aux : (M.bench i).rank c.aux = ((side p.n c.k : ℝ)^p.n)⁻¹

/-- Grid ingredients. -/
structure Ready (r : Roles I) (x : p.Box) : Prop where
  usage : Usage s.U s.K s.F r x.foot
  grows : Tendsto x.k s.U.f atTop
  loaded : ∀ᶠ i in s.U.f, p.Loaded s g (x i)

variable [AddCommGroup D]
variable (θ : ℚ →+ Entry I D)

/-- Authorized grid ingredients for a designated width axis of an edict. -/
structure Deploy (e : Edict M D ι) (x : p.Box) : Prop extends
    p.Ready e.st e.guard e.roles x where
  axis : p.Axis e.st θ
  license : p.Licensed θ e x.foot x.k

end Forge

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
