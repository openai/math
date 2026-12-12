module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.NoetherLefschetz
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Variation
public import OAI.NumberTheory.Transcendence.Geo.Betti.CupFlip

/-!
# Geometric input

For the approximation arguments we need:

* The primitive lattices with their intersection forms;
* negativity on the primitive part of Néron–Severi;
* bounds comparing negative self-intersection and degree of curves;
* existence of smooth curves for Néron–Severi classes of high
  enough degree compared to primitive length, locally uniform;
* primitivity of the hyperplane class.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry Filter CategoryTheory
open scoped Topology

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface

open Betti

lemma pairing_symm (X : SchFT ℂ) (x y) : pairing X x y = pairing X y x := by
  change compactTrace _ _ 2 (cup2 X x y) = _
  rw [cup2, cupH_comm]
  rw [show Cx.sign (2 * 2) = 1 by decide, one_smul]
  rfl

lemma chern_lattice {X : SchFT ℂ} (L) : chern X L ∈ lattice X := ⟨_,rfl⟩

lemma Curve.mem_NS {X : SchFT ℂ} (C : Curve X) : C.cl ∈ NS X :=
  Submodule.subset_span ⟨C,rfl⟩

namespace Deg
variable (n : Deg) (s : n.Space)

lemma d_pos : 0 < (n.d : ℝ) := by exact_mod_cast n.ge.trans_lt' (by decide)

/-- Intersection with h. -/
abbrev wt := pairing _ (n.hyperplane s)

/-- Primitive projection. -/
def prim : H2 (n.X s) →ₗ[ℝ] H2 (n.X s) where
  toFun x := x - (n.wt s x / n.d) • n.hyperplane s
  map_add' x y := by rw [map_add, add_div, add_smul]; abel
  map_smul' r x := by rw [map_smul, smul_eq_mul, mul_div_assoc, mul_smul, ← smul_sub]; rfl

lemma prim_apply (x) : n.prim s x = x - (n.wt s x / n.d) • n.hyperplane s := rfl

lemma prim_curve (C : Curve (n.X s)) : n.prim s C.cl = n.proj C := rfl

lemma prim_fixed {x} (h : n.wt s x = 0) : n.prim s x = x := by simp [prim_apply, h]

lemma hyperplane_lattice : n.hyperplane s ∈ lattice _ := chern_lattice _

def size (x : H2 (n.X s)) : ℝ := Real.sqrt (-pairing _ x x)

lemma size_smul (x) (r : ℝ) : n.size s (r • x) = |r| * n.size s x := by
  simp only [size, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← sq, ← mul_neg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- Basic topology and degree of the surface. -/
structure TopFacts : Prop where
  integral : IsIntegral (n.X s).X
  dim (x : (n.X s).X) : Order.height x + Order.coheight x = 2
  regular : BettiRegular ((n.X s).pt idC)
  compact : CompactSpace ((n.X s).pt idC)
  pureDim : Analytic.PureDim ((n.X s).pt idC) 2
  integral_pairing : ∀ x ∈ lattice _, ∀ y ∈ lattice _, ∃ z : ℤ, pairing (n.X s) x y = z
  square : n.wt s (n.hyperplane s) = n.d
  trace : Function.Injective (compactTrace ℝ ((n.X s).pt idC) 2)

namespace TopFacts
variable {n s} (T : n.TopFacts s)
include T

lemma wt_prim (x) : n.wt s (n.prim s x) = 0 := by
  rw [prim_apply, map_sub, map_smul, T.square, smul_eq_mul,
    div_mul_cancel₀ _ n.d_pos.ne', sub_self]

lemma prim_h : n.prim s (n.hyperplane s) = 0 := by
  rw [prim_apply, T.square, div_self n.d_pos.ne', one_smul, sub_self]

lemma nonzero : cup2 _ (n.hyperplane s) (n.hyperplane s) ≠ 0 := by
  apply T.trace.ne_iff.mp
  erw [map_zero]
  change n.wt s (n.hyperplane s) ≠ 0
  rw [T.square]
  exact n.d_pos.ne'

lemma by_cup (x y) :
    cup2 (n.X s) x y = (pairing _ x y / n.d) • cup2 _ (n.hyperplane s) (n.hyperplane s) := by
  apply T.trace
  erw [map_smul]
  change pairing _ x y = _ * n.wt s (n.hyperplane s)
  rw [T.square, div_mul_cancel₀ _ n.d_pos.ne']

lemma cup_zero {x} (hx : n.wt s x = 0) :
    cup2 _ (n.hyperplane s) x = 0 := by
  rw [T.by_cup, show pairing _ (n.hyperplane s) x = 0 from hx, zero_div, zero_smul]

lemma wt_int {x} (h : x ∈ lattice (n.X s)) : ∃ z : ℤ, n.wt s x = z :=
  T.integral_pairing _ (n.hyperplane_lattice s) _ h

lemma scale_primitive {x} (h : x ∈ lattice (n.X s)) :
    (n.d : ℝ) • n.prim s x ∈ n.primitive s := by
  refine ⟨?_,show n.wt s _ = 0 by rw [map_smul, T.wt_prim, smul_zero]⟩
  obtain ⟨z,hz⟩ := T.wt_int h
  rw [prim_apply, smul_sub, ← mul_smul, mul_div_cancel₀ _ n.d_pos.ne', hz,
    Nat.cast_smul_eq_nsmul, Int.cast_smul_eq_zsmul]
  exact (lattice _).sub_mem (nsmul_mem h _) ((lattice _).smul_mem _ (n.hyperplane_lattice _))

end TopFacts

/-- Hodge and curve facts. -/
structure GeoFacts extends n.TopFacts s where
  good : n.Good s
  slice (C : Curve (n.X s)) : ∀ᶠ a in generalCoefficients n.fmt.J ℂ,
    (C.slice (n.eqn s).ι a).Finite ∧ ((C.slice (n.eqn s).ι a).ncard : ℝ) = n.degree C
  hodge : NS (n.X s) = lattice _ ⊓ (hdg _).restrictScalars ℤ
  chern_image : (NS (n.X s) : Set _) = Set.range (chern (n.X s))
  negative (x) (d : x ∈ hdg (n.X s)) (w : n.wt s x = 0) (ne : x ≠ 0) :
    pairing _ x x < 0
  degree (C : Curve (n.X s)) : 1 ≤ n.degree C

namespace GeoFacts
variable {n s} (G : n.GeoFacts s)
include G

lemma mem_NS {x} :
    x ∈ NS (n.X s) ↔ x ∈ lattice _ ∧ x ∈ hdg _ := by rw [G.hodge]; rfl

lemma hyper_NS : n.hyperplane s ∈ NS _ := by
  rw [← SetLike.mem_coe, G.chern_image]
  exact ⟨_,rfl⟩

lemma hyper_hdg : n.hyperplane s ∈ hdg _ := (G.mem_NS.mp G.hyper_NS).2

lemma prim_hdg {x} : n.prim s x ∈ hdg _ ↔ x ∈ hdg _ := by
  rw [prim_apply]
  exact (hdg _).sub_mem_iff_left ((hdg _).smul_mem _ G.hyper_hdg)

lemma proj_hdg (C : Curve (n.X s)) : n.proj C ∈ hdg _ :=
  G.prim_hdg.mpr (G.mem_NS.mp C.mem_NS).2

lemma size_sq {x} (h : x ∈ hdg (n.X s)) (w : n.wt s x = 0) :
    n.size s x ^ 2 = -pairing _ x x := by
  apply Real.sq_sqrt
  by_cases hx : x = 0
  · simp [hx]
  · exact neg_nonneg.mpr (G.negative _ h w hx).le

end GeoFacts

structure Bounds (K : ℝ) : Prop where
  upper (C : Curve (n.X s)) : n.size s (n.proj C) ≤ K * n.degree C
  lower (x) (h : x ∈ NS (n.X s))
      (b : K * (1 + n.size s (n.prim s x)) < n.wt s x) :
    ∃ C : Curve (n.X s), C.IsSmooth ∧ C.cl = x

end Deg

/-- Assembly node for geometric inputs. -/
class Geometry : Prop where
  basic {n : Deg} {s} (hs : n.Good s) : n.GeoFacts s
  uniform {n : Deg} {s} (hs : n.Good s) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in 𝓝 s, n.Good t → n.Bounds t K
  extendsPP (n : Deg) :
    ∃ h₀ ∈ lattice n.PP, ∀ s, n.Good s → n.hyperplane s = n.ambient s h₀
  unit (n : Deg) :
    ∃ s, n.Good s ∧ ∃ x ∈ lattice _, n.wt s x = 1

namespace Deg
variable [Geometry] (n : Deg)

/-- Concrete intersection form for applying the variation result. -/
def inter : n.Inter where
  h := n.hyperplane
  B s := pairing (n.X s)
  extendsPP := Geometry.extendsPP n
  h_lattice s _ := n.hyperplane_lattice s
  h_hdg _ hs := (Geometry.basic hs).hyper_hdg
  square _ hs := (Geometry.basic hs).square
  nonzero _ hs := (Geometry.basic hs).nonzero
  by_cup _ hs := (Geometry.basic hs).by_cup

namespace Inter.Move
variable {n} {s t : n.Space} (T : n.inter.Move s t)

lemma hyper : T.e (n.hyperplane s) = n.hyperplane t := T.map_h

lemma pair (x y) :
    Surface.pairing _ (T.e x) (T.e y) = Surface.pairing _ x y := T.pairing _ _

lemma wt (x) : n.wt t (T.e x) = n.wt s x := by
  rw [Deg.wt, ← T.hyper, T.pair]

lemma prim (x) : n.prim t (T.e x) = T.e (n.prim s x) := by
  rw [prim_apply, T.wt, prim_apply, map_sub, map_smul, T.hyper]

lemma primitive (x) : T.e x ∈ n.primitive t ↔ x ∈ n.primitive s := by
  change (T.e x ∈ lattice _ ∧ n.wt t (T.e x) = 0) ↔ _
  rw [T.integral, T.wt]; rfl

lemma size (x) : n.size t (T.e x) = n.size s x := by rw [Deg.size, T.pair]; rfl

end Inter.Move

lemma rank_H (v : Variation) {s} (hs : n.Good s) :
    Module.finrank ℝ (H2 (n.X s)) = n.b + 1 :=
  ((v n n.inter).1 _ hs).1

lemma unit (v : Variation) {s} (hs : n.Good s) :
    ∃ x ∈ lattice _, n.wt s x = 1 := by
  obtain ⟨_,ht,x,hx,h⟩ := Geometry.unit n
  obtain ⟨T⟩ := (v n n.inter).2.1 _ ht _ hs
  exact ⟨T.e x,(T.integral _).mpr hx,(T.wt _).trans h⟩

end Deg
end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface
