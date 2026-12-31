module

public import OAI.NumberTheory.Langlands.TensorPP.TensorPP
public import OAI.NumberTheory.Langlands.RankPP.Ranked

/-!
# Wire systems

A bundle used pervasively: a rank predicate system with tensor operations.
For example, over an arithmetic category of neutral bundles (wires), this packages
all cuts, or just a class of cuts (e.g. horizontal cuts), together with rank.
Also used for less rich wire categories, for example free wires indexed by some
vocabulary.

`S.Independent` states multiplicativity of rank on rectangles. It holds in many,
but not all, applications. No completeness assumed by default.

* `S.pred X` cut type with `rk` and `dist`; lattice, `S.map`, `S.pre`.
* `S.ten.cyl Y p` cut `p` × unconstrained on `Y`; likewise `lcyl`, `rect`.
* `S.mass X` total rank of wire `X`.
* `S.Complete` all predicate types metrically complete, from RankPP.

Follow RankPP advised usage regarding definitional equality and instances.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

universe u

/-- A wire system: a rank predicate system with tensor operations. -/
structure WireSys (C : Ac.{u}) [Tensor C] extends RankPP C ℝ where
  ten : TensorPP toRawPP
  len_unit : len (⊤ : toRankPP.pred (tUnit C)) = 1
  len_cyl (Y : C) {X} (p : toRankPP.pred X) :
    len (ten.cyl Y p) = len p * len (⊤ : toRankPP.pred Y)

namespace WireSys

variable {C : Ac.{u}} [Tensor C] (S : WireSys C) {X Y : C}

instance : CoeOut (WireSys C) (RankPP C ℝ) := ⟨WireSys.toRankPP⟩

/-- Mass of a wire. -/
def mass (X : C) : ℝ := rk (⊤ : S.pred X)

@[simp] theorem rk_top : rk (⊤ : S.pred X) = S.mass X := rfl

theorem rk_le_mass (p : S.pred X) : rk p ≤ S.mass X :=
  rk_mono le_top

theorem mass_nonneg (X : C) : 0 ≤ S.mass X := by
  have h : rk (⊥ : S.pred X) = 0 := S.len.bot
  rw [← h]
  exact S.rk_le_mass _

@[simp] theorem mass_unit : S.mass (tUnit C) = 1 := S.len_unit

theorem rk_cyl (Y : C) (p : S.pred X) :
    rk (S.ten.cyl Y p) = rk p * S.mass Y :=
  S.len_cyl _ p

@[simp] theorem mass_tensor (X Y : C) : S.mass (X ⊗ₒ Y) = S.mass X * S.mass Y := by
  simpa only [TensorPP.cyl_top, rk_top] using S.rk_cyl Y (⊤ : S.pred X)

/-- Independence law. -/
class Independent : Prop where
  rect {X Y : C} (p : S.pred X) (q : S.pred Y) : rk (S.ten.rect p q) = rk p * rk q

theorem rk_rect [S.Independent] (p : S.pred X) (q : S.pred Y) :
    rk (S.ten.rect p q) = rk p * rk q :=
  Independent.rect p q

end WireSys

end OAI.NumberTheory.Langlands
