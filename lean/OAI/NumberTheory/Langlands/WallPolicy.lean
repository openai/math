module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Tiny
public import OAI.NumberTheory.Langlands.AG.Rows
public import OAI.NumberTheory.Langlands.AG.GD.Tile
public import OAI.NumberTheory.Langlands.AG.GD.Airy
public import OAI.NumberTheory.Langlands.AG.FlatDefs

/-!
# Bunker policies

Our abstract stock of farms contains enough refinements for three
operations: splitting fees, lifting invariant ideals, and lifting
also some ratios of sections.

* Splitting fees allows computing pointwise min on rational vertical
  divisors.
* Given an invariant ideal on the special fibre, we can principalize
  with a vertical fee up to refinement. Also, that fee is negative
  enough to transfer interior positivity.
* Similarly for a tuple of sections. Here we also need the fractions
  formed by dividing the old sections by the new exceptional parameter.
  We keep just nonvanishing data, with the upper bound on that parameter.

These policies are separate from any horizontal widths or charges.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands

open AG

/-- Finite rank bounded by `d` on orbit closures (here the smallest
stable closed sets through a given point). -/
def AG.GD.Short {k : Type} [CommRing k] {X : Space k} (G : GD X) (d : ℕ) : Prop :=
  ∃ rank : X.Pt → ℕ, (∀ x, rank x ≤ d) ∧
    ∀ ⦃x y⦄, G.hull {x} < G.hull {y} → rank x < rank y

namespace LatticeModifications.Wall

variable {R : Roster} {S : Shape R}

namespace Farm

open VDivR
variable {O P : Layer S}


structure Day (M : Farm O) (dim : ℕ) : Prop where
  sees : M.Sees
  good : M.param.Good
  center (x) : ∃ t : M.param.Touch, t.center = Space.ptMap M.spIncl x
  rows : Nonempty M.param.Rows
  chart : Charted M.special.space
  airy : M.special.gd.Airy
  tiled : M.special.gd.Tiled
  flat : Flat M.special.gd.src
  short : M.special.gd.Short dim

namespace Transplant

variable {M : Farm O} {N : Farm P}

/-- Matching old fee readings. Depth factors account for
touches being normalized separately. -/
def Match (f : M.Transplant N) (r s : ℝ)
    (x : M.param.Touch) (y : N.param.Touch) : Prop :=
  ∀ d, s * y.eval (f.fee d) = r * x.eval d

structure Transfer (f : M.Transplant N) (r s : ℝ) : Prop extends f.OK where
  ratio : ∃ q : ℚ, r = q * s ∧ f.fee (VDivR.scalar _) = q • VDivR.scalar _
  down (y) : ∃ x, f.Match r s x y
  up (x) : ∃ y, f.Match r s x y
  relative : ∃ d, Eff d ∧ f.Virtue d

def Parts (f : M.Transplant N) (d e : VDivR M.param) : Prop :=
  ∃ c l r, Eff c ∧ Eff l ∧ Eff r ∧
    f.fee d = c+l ∧ f.fee e = c+r ∧ Disjoint (N.supp l) (N.supp r)


/-- After division, the new sections together with the complementary
parameter (fee `e`) have no common zero. The old sections are
their products with the exceptional parameter (fee `d`), in the
sense of zero sets. -/
structure Fractions (f : M.Transplant N) {α : Type}
    (L : α → EPic M.special.gd) (U : α → Set M.special.space.Pt)
    (d e : VDivR N.param) (V : α → Set N.special.space.Pt) : Prop where
  eff : Eff d
  complement : Eff e
  total : ∃ q : ℚ, 0 < q ∧ d + e = q • VDivR.scalar _
  shade (a) : (EPicR.pull f.map (RealCoeff.of (L a)) - N.cl d).Shade (V a)
  cover : N.supp e ⊆ ⋃ a, V a
  product (a) : Space.ptMap f.sp ⁻¹' U a = V a ∩ (N.supp d)ᶜ

end Transplant
end Farm

namespace Bunker

variable (B : Bunker S)

/-- Geometric refinement policy. -/
structure Policy : Prop extends B.Filtered where
  positive (i) : 0 < B.depth i
  day (i) : (B.M i).Day B.dim
  transfer {i j f} : f ∈ B.moves i j → f.Transfer (B.depth i) (B.depth j)
  split (i) {d e} : VDivR.Eff d → VDivR.Eff e →
    ∃ j, ∃ f ∈ B.moves i j, f.Parts d e
  tiny (i J) : (B.M i).Level J →
    ∃ j, ∃ f ∈ B.moves i j, ∃ d, f.Claims J d ∧ f.Virtue d
  tuple (i) {α : Type} [Finite α] (L : α → _) (U : α → _) : (∀ a, EPic.Cut (L a) (U a)) →
    ∃ j, ∃ f ∈ B.moves i j, ∃ d e V, f.Fractions L U d e V ∧ f.Virtue d

namespace Policy

variable {B} (h : B.Policy)
include h

lemma trim {P} (hp : B.Up P) (ex : ∃ i, P i) : (B.trim P).Policy where
  toFiltered := h.toFiltered.trim hp ex
  positive i := h.positive i.val
  day i := h.day i.val
  transfer hf := h.transfer hf
  split i _ _ hd he := by
    obtain ⟨j,f,hf,s⟩ := h.split i.val hd he
    exact ⟨⟨j,hp (below hf) i.property⟩,f,hf,s⟩
  tiny i J hJ := by
    obtain ⟨j,f,hf,s⟩ := h.tiny i.val J hJ
    exact ⟨⟨j,hp (below hf) i.property⟩,f,hf,s⟩
  tuple i _ _ L U hu := by
    obtain ⟨j,f,hf,s⟩ := h.tuple i.val L U hu
    exact ⟨⟨j,hp (below hf) i.property⟩,f,hf,s⟩

lemma above (i) : (B.above i).Policy := h.trim (h.up i) ⟨i,h.refl i⟩

end Policy
end Bunker
end LatticeModifications.Wall
end OAI.NumberTheory.Langlands
