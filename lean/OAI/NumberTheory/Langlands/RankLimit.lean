module

public import OAI.NumberTheory.Langlands.RankedBasic
public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Maps realizing ultralimits of ranked lattices

A `RankLimit U L c M` presents `M` or a sublattice thereof as an ultralimit
of bounded ranked lattices `L i` after scaling ranks by `c i`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter

/-- An ultralimit on ranked lattices. No surjectivity or completeness required.
`c i` is a rank multiplier. -/
structure RankLimit {I : Type*} (U : UFrame I) (L : I → Type*) (c : I → ℝ) (M : Type*)
    [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)] [∀ i, Ranked (L i)]
    [Lattice M] [BoundedOrder M] [Ranked M]
    extends BoundedLatticeHom (∀ i, L i) M where
  nonneg : ∀ᶠ i in U.f, 0 ≤ c i
  tendsto_rk' (x : ∀ i, L i) : Tendsto (fun i => c i * rk (x i)) U.f (nhds (rk (toFun x)))

namespace RankLimit

variable {I : Type*} {U : UFrame I} {L : I → Type*} {c : I → ℝ} {M : Type*}
  [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)] [∀ i, Ranked (L i)]
  [Lattice M] [BoundedOrder M] [Ranked M]

instance : FunLike (RankLimit U L c M) (∀ i, L i) M where
  coe f := f.toFun
  coe_injective := by
    rintro ⟨f, _, _⟩ ⟨g, _, _⟩ h
    cases DFunLike.coe_injective (show ⇑f = ⇑g from h)
    rfl

instance : BoundedLatticeHomClass (RankLimit U L c M) (∀ i, L i) M where
  map_sup f := f.map_sup'
  map_inf f := f.map_inf'
  map_top f := f.map_top'
  map_bot f := f.map_bot'

@[ext]
theorem ext {f g : RankLimit U L c M} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

variable (f : RankLimit U L c M)

@[simp]
theorem coe_toBoundedLatticeHom : ⇑f.toBoundedLatticeHom = f := rfl

theorem tendsto_rk (x : ∀ i, L i) :
    Tendsto (fun i => c i * rk (x i)) U.f (nhds (rk (f x))) :=
  f.tendsto_rk' x

theorem tendsto_gap (x y : ∀ i, L i) :
    Tendsto (fun i => c i * gap (x i) (y i)) U.f (nhds (gap (f x) (f y))) := by
  simpa only [gap, mul_sub, map_inf f x y] using! (f.tendsto_rk x).sub (f.tendsto_rk (x ⊓ y))

theorem tendsto_rdist (x y : ∀ i, L i) :
    Tendsto (fun i => c i * rdist (x i) (y i)) U.f (nhds (rdist (f x) (f y))) := by
  simpa only [rdist, mul_add] using (f.tendsto_gap x y).add (f.tendsto_gap y x)

variable {x y : ∀ i, L i}

theorem le_iff :
    f x ≤ f y ↔ Tendsto (fun i => c i * gap (x i) (y i)) U.f (nhds 0) := by
  rw [← gap_eq_zero]
  exact ⟨fun h => h ▸ f.tendsto_gap x y, tendsto_nhds_unique (f.tendsto_gap x y)⟩

theorem eq_iff :
    f x = f y ↔ Tendsto (fun i => c i * rdist (x i) (y i)) U.f (nhds 0) := by
  rw [← rdist_eq_zero]
  exact ⟨fun h => h ▸ f.tendsto_rdist x y, tendsto_nhds_unique (f.tendsto_rdist x y)⟩

theorem mono (h : ∀ᶠ i in U.f, x i ≤ y i) : f x ≤ f y := by
  rw [f.le_iff]
  apply tendsto_const_nhds.congr'
  filter_upwards [h] with i hi
  exact (mul_eq_zero_of_right (c i) (gap_eq_zero.mpr hi)).symm

theorem congr (h : ∀ᶠ i in U.f, x i = y i) : f x = f y :=
  le_antisymm (f.mono (h.mono fun _ hi => hi.le)) (f.mono (h.mono fun _ hi => hi.ge))

end RankLimit

end OAI.NumberTheory.Langlands
