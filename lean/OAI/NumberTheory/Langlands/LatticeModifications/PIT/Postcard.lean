module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rack

/-!
# Annual capsule credentials
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT


open Supply

namespace Capsule
open Forge

variable {N : Ac.{0}} [Tensor N] {r : Graded N Grade}

/-- Annual material credential on arbitrary inventory with arbitrary
coupon criterion. Equivalent to `Loaded` on a machine. -/
structure Packed (p : Blueprint) (K : Kit) (F : Face) (rank : N → ℝ)
    {β : Type} (pass : ℕ → β → ButtonPass r) (c : Capsule r p.n β) : Prop where
  chip j : Chip p.x p.mark K F c.foot c.k (c.word j)
  disj : Pairwise (fun j k => Disjoint (c.word j) (c.word k))
  spark j d : pass c.k d (c.word j) (c.spark j d)
  anchor : c.anchor ⊆ c.foot
  anchor_disj j : Disjoint c.anchor (c.word j)
  balance : c.anchor.width = -p.total c.k
  aux : rank c.aux = ((side p.n c.k : ℝ)^p.n)⁻¹

/-- Capsule shape data. -/
def issue {β : Type} {n : ℕ} (c : Capsule r n β) {N' : Ac.{0}} [Tensor N']
    {r' : Graded N' Grade} (spark' : (j : Keys (n+1) c.k) → β → r'.Mover (c.word j))
    (aux' : N') : Capsule r' n β where
  k := c.k
  foot := c.foot
  word := c.word
  spark := spark'
  anchor := c.anchor
  aux := aux'

end Capsule

namespace Forge

variable {I : Type} {M : Machine I}

abbrev admits (p : Forge M) (g : Guard M) (i : I) (k : ℕ) (d : p.net.mode i) : ButtonPass (M.R i) :=
  fun _ => p.Valid g i k d

theorem loaded_iff_packed (p : Forge M) (s : Station I) (g : Guard M) (i : I) (c) :
    p.Loaded s g c ↔ c.Packed p.blueprint (s.K i) s.F (M.bench i).rank (p.admits g i) := by
  constructor <;> (rintro ⟨a,b,c,d,e,f,g⟩; exact ⟨a,b,c,d,e,f,g⟩)

end Forge
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
