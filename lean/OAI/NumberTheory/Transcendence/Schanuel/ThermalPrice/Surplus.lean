module

public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.GeometricMean
public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.SharpBounds
public import Mathlib.Algebra.Order.BigOperators.Expect

/-!
## Surplus and its nonnegativity
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

def frost (v : Profile) (L : Layout Plane X) (x : X → K) := Real.log (cold v L x)

structure NonzeroIntegral (x : X → K) : Prop where
  ne : x ≠ 0
  int (i) : IsIntegral ℤ (x i)

def priceAt (p : LocalFamily K v t) (c : LocalIndex K) : LocalPrice v c t := (p c).val

lemma priceAt_triangle (p : LocalFamily K v t) (c : LocalIndex K) : (priceAt p c).TriangleBound := (p c).property

variable [NumberField K]

/-- Average arch log price -/
def arch [Finite X] (p : LocalFamily K v t) (L : Layout Plane X) (x : X → K) :=
  𝔼 σ, (priceAt p (some σ)).log L x

def surplus [Finite X] (L : Layout Plane X) (x : X → K) (p : LocalFamily K v t) :=
  arch p L x + (priceAt p none).log L x - 2 * frost v L x

lemma nonneg_of_grown [Fintype X] [Nonempty X] (hb : Height K v)
    (p : LocalFamily K v t) {x : X → K} (hx : NonzeroIntegral x)
    (hL : LX.supp ⊆ s) (hu : 0 < v.overhead s)
    (hg : ∀ c, PowerGrowth (priceAt p c) (v.overhead s + t) LX x) :
    0 ≤ surplus LX x p := by
  by_contra! hn
  obtain ⟨δ,hd,d⟩ := exists_between (show 0 < -surplus LX x p / 4 by
    exact div_pos (neg_pos.mpr hn) (by norm_num))
  let a := frost v LX x - δ
  let err (c : LocalIndex K) := ((priceAt p c).log LX x + δ - a) / t
  have ht := (priceAt p none).tpos
  have he : (𝔼 σ, (err (some σ) + err none)) < 0 := by
    rw [Finset.expect_add_distrib,Fintype.expect_const]
    unfold err
    rw [← Finset.expect_div,Finset.expect_sub_distrib,Finset.expect_add_distrib,
      Fintype.expect_const,Fintype.expect_const,← add_div,div_lt_iff₀ ht,zero_mul]
    unfold a
    unfold surplus arch at d
    linarith only [d]
  rw [Fintype.expect_eq_sum_div_card, div_lt_iff₀ (by positivity), zero_mul] at he
  have ec (c : LocalIndex K) : (priceAt p c).log LX x < a + err c * t := by
    unfold err
    rw [div_mul_cancel₀ _ ht.ne', add_sub_cancel]
    exact lt_add_of_pos_right _ hd
  refine hb LX x hx.ne hx.int (fun σ => err (some σ)) _ δ hd he ?_
  filter_upwards [eventually_all.mpr fun c => (hg c).split hL hu (ec c)] with n h
  obtain ⟨y,hy,hy'⟩ := h none
  exact ⟨fun σ => h (some σ),y,hy,dy_bound (Real.exp_pos _) (obs_none_le.mp hy')⟩

/-- Fundamental product inequality for some LocalFamily (depending on the test x). -/
theorem surplus_survives (hb : Height K v) (hv : v.Tight) (ht : 0 < t)
    [Finite X] (L : Layout Plane X) {x : X → K} (hx : NonzeroIntegral x) :
    ∃ p : LocalFamily K v t, 0 ≤ surplus L x p := by
  let := Fintype.ofFinite X
  let : Nonempty X := (Function.ne_iff.mp hx.ne).nonempty
  obtain ⟨a,b,hab⟩ := exists_pair_ne Plane
  let S := insert a (insert b L.finite_supp.toFinset)
  have hs : 1 < S.card := Finset.one_lt_card.mpr ⟨a,by simp [S],b,by simp [S],hab⟩
  have hL : L.supp ⊆ S := fun i hi => by simp [S,hi]
  have hu := hv.pos hs
  choose P hP hg using fun c => exists_price v c ht (le_add_of_nonneg_left hu.le) L hx.ne
  exact ⟨fun c => ⟨P c, (P c).sharpen hv (add_pos hu ht) (hP c)⟩,
    nonneg_of_grown hb _ hx hL hu hg⟩

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
