module

public import Mathlib.Algebra.Module.LinearMap.Rat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Atlas
public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.GoodHeat.Heat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Grove.Sample
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.ManyUnits

import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Unique

/-!
# Tile prices

A lab measures prices at nodes of a grove. A sample then gives prices on patch
tiles. `HavePrices` asks these be extendible to coherent and absolutely continuous
prices on the local-rational atlas.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Measured

open Trop CategoryTheory

variable {k : Type} [Field k] {R : CommAlgCat.{0} k}

/-- A grove of prices with the heat comparison property. -/
structure Lab (R : CommAlgCat.{0} k) (G : Type) where
  S : Grove R G
  rt : G
  a : G → Price k R
  heat : GoodHeat S a
  many : ManyUnits k R

lemma cover_sys (h : ManyUnits k R) (D : Trop k R) :
    ∃ X : System k R, 1 ≤ X ∧ D ≤ X.term := by
  obtain ⟨n, hn, X, Y, e⟩ := exists_scaled (D ⊔ 0)
  obtain ⟨u, Z, hz, rfl⟩ := h.normalize Y
  have hz' := System.term_mono hz
  rw [System.term_one] at hz'
  refine ⟨X * System.single k u⁻¹ ⊔ 1, le_sup_right, le_trans (le_trans le_sup_left
    (le_self_nsmul (show 0 ≤ D ⊔ 0 from le_sup_right) hn.ne')) ?_⟩
  refine le_trans ?_ (System.term_mono le_sup_left)
  rw [e,System.term_mul,System.term_mul,System.term_single,System.term_single,prin_inv,← sub_eq_add_neg]
  exact sub_le_sub_left (le_add_of_nonneg_right hz') _

variable {G : Type}

namespace Lab
variable (L : Lab R G)

/-- Price payoff of a fixed term. -/
def pay : Trop k R →ₗ[ℚ] (G → ℝ) :=
  LinearMap.pi fun g => (L.a g).toLinearMap

lemma cost (X : System k R) : L.S.Cost L.rt (L.pay X.term) where
  nonneg {g} _ := by
    change 0 ≤ L.a g X.term
    obtain ⟨u,Y,hy,rfl⟩ := L.many.normalize X
    rw [System.term_mul,System.term_single,_root_.map_add,Price.prin_eq,zero_add]
    exact (L.a g).nonneg (by simpa using System.term_mono hy)
  split {g} _ b :=
    L.many.price_mono
      ((L.a (L.S.ker g b)).scale (sub_nonneg.mpr (L.S.size_le_one g b)) +
        (L.a (L.S.quot g b)).scale (L.S.size_nonneg g b))
      (L.a g) (L.heat.split g b) _

lemma valid (D : Trop k R) : L.S.Valid L.rt (L.pay D) := by
  obtain ⟨X, _, hx⟩ := cover_sys L.many |D|
  exact ⟨_,L.cost X,fun g _ => ((L.a g).abs_le D).trans ((L.a g).mono hx)⟩

abbrev Sample := L.S.Sample L.rt

variable (m : L.Sample)

/-- Price measured on a tile. -/
def price (s : m.P.Tile) : Price k R where
  toLinearMap := AddMonoidHom.toRatLinearMap
    { toFun := fun D => (m.read s).val (L.pay D)
      map_zero' := by simp
      map_add' := by
        intro D E
        rw [map_add, Grove.Trial.add _ (L.valid D) (L.valid E)] }
  nonneg' {D} h := (m.read s).nonneg (L.valid D) (fun g _ => (L.a g).nonneg h)
  prin_eq' u := by
    change (m.read s).val (L.pay _) = _
    rw [show L.pay (prin k u) = 0 from funext fun g => (L.a g).prin_eq u,
      Grove.Trial.zero]

lemma price_split {s l r} (d : Split s l r) (D) :
    L.price m s D = L.price m l D + L.price m r D :=
  m.glue d (L.valid D)

@[simp] lemma price_bot (D) : L.price m ⊥ D = 0 := m.bot (L.valid D)

end Lab

namespace Atlas

variable {P : Patch R} (A : Atlas R P) {s t u : P.Tile}

/-- Forward map to the tile. -/
abbrev sendT (s) := map (A.inc s).hom

/-- Forward map to a subtile. -/
abbrev resT (h : t ≤ s) := map (A.res h).hom

lemma resT_id (D : Trop k (A.F s)) : A.resT le_rfl D = D := by
  unfold resT
  rw [A.id]
  exact map_id D

lemma resT_resT (h : t ≤ s) (g : u ≤ t) (D) :
    A.resT g (A.resT h D) = A.resT (g.trans h) D := by
  unfold resT
  rw [← A.comp h g]
  exact (Trop.map_comp ..).symm

lemma resT_send (h : t ≤ s) (D) :
    A.resT h (A.sendT s D) = A.sendT t D := by
  unfold resT sendT
  rw [← A.natural h]
  exact (Trop.map_comp ..).symm

end Atlas

variable {P : Patch R}

/-- Diffuse and coherent tile prices. -/
structure TilePrices (A : Atlas R P) where
  val (s) : Price k (A.F s)
  split {s l r} (d : Split s l r) (D) :
    val s D = val l (A.resT d.left D) + val r (A.resT d.right D)
  ac {s} (D : Trop k (A.F s)) (ε : ℝ) : 0 < ε → ∃ δ, 0 < δ ∧
    ∀ t (h : t ≤ s), P.mass t ≤ δ → val t (A.resT h D) ≤ ε

namespace TilePrices
variable {A : Atlas R P} (T : TilePrices A) {s t : P.Tile}

lemma mono {D : Trop k (A.F s)} (hd : 0 ≤ D) (h : t ≤ s) :
    T.val t (A.resT h D) ≤ T.val s D := by
  rw [T.split (split_cut h)]
  exact le_add_of_nonneg_right ((T.val _).nonneg
    ((map_zero _).ge.trans (Trop.map_mono _ hd)))

@[simp] lemma bot (D) : T.val ⊥ D = 0 := by
  simpa [A.resT_id] using show T.val ⊥ D = _ + _ from
    T.split ⟨disjoint_bot_left, sup_idem _⟩ D

end TilePrices

/-- A measurement extending samples from a lab. -/
structure Lab.Measurement (L : Lab R G) where
  m : L.Sample
  A : Atlas R m.P
  T : TilePrices A
  price (s D) : T.val s (A.sendT s D) = L.price m s D

variable (k) in
/-- Availability of tile prices extending sampled measurements. -/
class HavePrices : Prop where
  exists_measurement {R : CommAlgCat.{0} k} {G : Type} (L : Lab R G) : Nonempty L.Measurement

end OAI.NumberTheory.Langlands.FundamentalCurve.Measured
