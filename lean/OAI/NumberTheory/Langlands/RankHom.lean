module

public import OAI.NumberTheory.Langlands.RankedBasic
public import Mathlib.Order.Hom.BoundedLattice

/-!
# Maps between ranked lattices

A `RankHom` preserves all the finitary lattice operations including bounds, and scales
the valuation by a nonnegative real. The scale is data (relevant for a zero-rank source).
For complete rank lattices this will also imply preservation of arbitrary joins and meets.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

/-- A rank-scaled bounded lattice homomorphism. -/
structure RankHom (L M : Type*) [Lattice L] [BoundedOrder L] [Ranked L]
    [Lattice M] [BoundedOrder M] [Ranked M] extends BoundedLatticeHom L M where
  scale : ℝ
  scale_nonneg : 0 ≤ scale
  rk_apply' (x : L) : rk (toFun x) = scale * rk x

namespace RankHom

variable {L M N : Type*} [Lattice L] [BoundedOrder L] [Ranked L]
  [Lattice M] [BoundedOrder M] [Ranked M] [Lattice N] [BoundedOrder N] [Ranked N]

-- Not `FunLike` because of the extra data.
instance : CoeFun (RankHom L M) (fun _ => L → M) := ⟨fun f => f.toBoundedLatticeHom⟩

@[ext]
theorem ext {f g : RankHom L M} (h : ∀ x, f x = g x) (hs : f.scale = g.scale) : f = g := by
  have : f.toBoundedLatticeHom = g.toBoundedLatticeHom := DFunLike.ext _ _ h
  cases f; cases g; cases this; cases hs; rfl

variable (f : RankHom L M)

@[simp]
theorem rk_apply (x : L) : rk (f x) = f.scale * rk x :=
  f.rk_apply' x


theorem monotone : Monotone f := OrderHomClass.monotone f.toBoundedLatticeHom

@[simp]
theorem gap_apply (x y : L) : gap (f x) (f y) = f.scale * gap x y := by
  rw [gap, ← map_inf, rk_apply, rk_apply, gap, mul_sub]

@[simp]
theorem rdist_apply (x y : L) : rdist (f x) (f y) = f.scale * rdist x y := by
  simp only [rdist, gap_apply, mul_add]

theorem le_iff_le (h : 0 < f.scale) (x y : L) : f x ≤ f y ↔ x ≤ y := by
  rw [← gap_eq_zero, gap_apply, mul_eq_zero, gap_eq_zero, or_iff_right h.ne']

theorem injective (h : 0 < f.scale) : Function.Injective f := by
  intro x y he
  exact le_antisymm ((f.le_iff_le h x y).mp he.le) ((f.le_iff_le h y x).mp he.ge)

/-- Identity. -/
def id (L : Type*) [Lattice L] [BoundedOrder L] [Ranked L] : RankHom L L where
  toBoundedLatticeHom := BoundedLatticeHom.id L
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' _ := (one_mul _).symm

@[simp] theorem id_scale : (id L).scale = 1 := rfl
@[simp] theorem id_apply (x : L) : id L x = x := rfl

/-- Composition. -/
def comp (g : RankHom M N) (f : RankHom L M) : RankHom L N where
  toBoundedLatticeHom := g.toBoundedLatticeHom.comp f.toBoundedLatticeHom
  scale := g.scale * f.scale
  scale_nonneg := mul_nonneg g.scale_nonneg f.scale_nonneg
  rk_apply' x := show rk (g (f x)) = _ by rw [rk_apply, rk_apply, mul_assoc]


@[simp] theorem comp_scale (g : RankHom M N) (f : RankHom L M) :
    (g.comp f).scale = g.scale * f.scale := rfl
@[simp] theorem comp_apply (g : RankHom M N) (f : RankHom L M) (x : L) :
    g.comp f x = g (f x) := rfl

end RankHom

end OAI.NumberTheory.Langlands

