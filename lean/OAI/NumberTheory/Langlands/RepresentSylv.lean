module

public import OAI.NumberTheory.Langlands.Ac
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic

/-!
# Sylvester ranks

Compare P7, tests-sections (`lem:Ssylvester`, `lem:Srealization`) and P9, tp
(`price:envelopes:abelian`).
-/

@[expose] public section

universe u v

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac.{u}} {G : Type v} [AddCommMonoid G] [PartialOrder G]

/-- Upper triangular block matrix. Arguments in order first row, off-diagonal, second row;
i.e. diagonal blocks `f`, `g`, off-diagonal `t`. -/
def bip.upper {X Y X' Y' : C} (f : Mor X Y) (t : Mor X' Y) (g : Mor X' Y') :
    Mor (bip X X') (bip Y Y') :=
  map f g + snd ≫ₐ t ≫ₐ inl

/-- Sylvester rank conditions. We allow ordered values other than ℝ.

Nonnegativity follows from `zero` and `seq_left`.
-/
structure IsSylv (r : {X Y : C} → Mor X Y → G) : Prop where
  zero (X Y : C) : r (0 : Mor X Y) = 0
  seq_left {X Y Z : C} (f : Mor X Y) (g : Mor Y Z) : r (f ≫ₐ g) ≤ r f
  seq_right {X Y Z : C} (f : Mor X Y) (g : Mor Y Z) : r (f ≫ₐ g) ≤ r g
  diag {X Y X' Y' : C} (f : Mor X Y) (g : Mor X' Y') :
    r (bip.map f g) = r f + r g
  upper {X Y X' Y' : C} (f : Mor X Y) (t : Mor X' Y) (g : Mor X' Y') :
    r f + r g ≤ r (bip.upper f t g)

namespace IsSylv

variable {r : {X Y : C} → Mor X Y → G} (hr : IsSylv r) {X Y : C}

include hr

theorem nonneg (f : Mor X Y) : 0 ≤ r f := by
  simpa [hr.zero] using hr.seq_left f (0 : Mor Y Y)

theorem le_src (f : Mor X Y) : r f ≤ r (aid X) := by
  simpa using hr.seq_left (aid X) f

theorem le_tgt (f : Mor X Y) : r f ≤ r (aid Y) := by
  simpa using hr.seq_right f (aid Y)

end IsSylv

end OAI.NumberTheory.Langlands
