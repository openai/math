module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Alpha
import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.ManyUnits.Interpolation
import Mathlib.Tactic.LinearCombination

/-!
# Bilateral pencil chains

When a system with two generators acts along a bilateral chain in
the degree lattice, the infimum gain is attained along this chain
provided degrees are affine there. Uses a dyadic identity eliminating
the middle monomial.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Trop
open _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Trop.System

variable {k R : Type} [Field k] [CommRing R] [Algebra k R]

lemma two_units (h : ManyUnits k R) (X : System k R) {x y : R}
    (hX : X.sub = Submodule.span k {x, y}) :
    ∃ u v : Rˣ, X = single k u * pencil k (v : R) := by
  obtain ⟨u, -, hu⟩ := h.unit_seq X ![y, x] (by simpa using hX.symm)
  refine ⟨u 0, (u 0)⁻¹ * u 1, ?_⟩
  rw [pencil_unit, System.mul_sup, mul_one, ← single_mul, mul_inv_cancel_left]
  apply System.sub_injective
  rw [← hu _ Fin.val_injective, System.sub_sup, sub_single, sub_single,
    ← Submodule.span_insert]
  congr 1
  ext a
  simp [Fin.exists_fin_succ, eq_comm]

omit [Algebra k R] in
lemma scale_one {x y x' y' : R} (h : IsCoprime x y) (e : x*y' = y*x') :
    ∃ s : R, x' = s*x ∧ y' = s*y := by
  obtain ⟨a,b,h⟩ := h
  refine ⟨a*x'+b*y', ?_, ?_⟩
  · linear_combination -x' * h - b * e
  · linear_combination -y' * h + a * e


public lemma scale_unit {x y x' y' : R} (h : IsCoprime x y) (h' : IsCoprime x' y')
    (e : x*y' = y*x') : ∃ u : Rˣ, x' = ↑u*x ∧ y' = ↑u*y := by
  obtain ⟨s, rfl, rfl⟩ := scale_one h e
  obtain ⟨a,b,e'⟩ := h'
  have hs : IsUnit s := isUnit_iff_exists_inv.mpr
    ⟨a*x+b*y, by linear_combination e'⟩
  exact ⟨hs.unit, rfl, rfl⟩

lemma pair_scale {X Y : System k R} {x y x' y' : R}
    (hX : X.sub = Submodule.span k {x,y}) (hY : Y.sub = Submodule.span k {x',y'})
    (e : x*y' = y*x') :
    ∃ u : Rˣ, Y = single k u * X := by
  have aux (a b : R) (h : Ideal.span {a,b} = ⊤) : IsCoprime a b := by
    rwa [IsCoprime, ← Ideal.mem_span_pair, ← Ideal.eq_top_iff_one]
  obtain ⟨u, rfl, rfl⟩ := scale_unit
    (aux _ _ (X.span_full hX.symm))
    (aux _ _ (Y.span_full hY.symm)) e
  refine ⟨u, System.sub_injective ?_⟩
  rw [hY, System.sub_mul, sub_single, hX, Submodule.span_mul_span]
  simp [Set.image_insert_eq]


lemma bilateral_scale (h : ManyUnits k R)
    (X : ℤ → System k R) (x y : ℤ → R)
    (hs : ∀ i, (X i).sub = Submodule.span k {x i, y i})
    (he : ∀ i, x i * y (i+1) = y i * x (i+1)) :
    ∃ v : Rˣ, ∀ i, ∃ u : Rˣ, X i = single k u * pencil k (v : R) := by
  obtain ⟨u,v,hu⟩ := two_units h _ (hs 0)
  refine ⟨v, fun i => ?_⟩
  induction i using Int.induction_on with
  | zero => exact ⟨u, hu⟩
  | succ i ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := pair_scale (hs _) (hs _) (he i)
    exact ⟨b*a, by rw [hb, ha, ← mul_assoc, single_mul]⟩
  | pred i ih =>
    obtain ⟨a, ha⟩ := ih
    have he' := he (-(i:ℤ)-1)
    rw [sub_add_cancel, mul_comm, mul_comm (y (_-1))] at he'
    obtain ⟨b, hb⟩ := pair_scale (hs _) (hs _) he'.symm
    exact ⟨b*a, by rw [hb, ha, ← mul_assoc, single_mul]⟩


variable (k) in
lemma cube_pencil (v : Rˣ) :
    let X := pencil k (v : R)
    X * (X * X) = pencil k ((v^2 : Rˣ) : R) * X := by
  dsimp only
  rw [pencil_unit, pencil_unit, pow_two, single_mul]
  simp only [System.mul_sup, System.sup_mul, one_mul, mul_one, mul_assoc]
  ac_rfl

namespace LatticeData

variable {L : Type*} [Lattice L] (w : LatticeData k R L)
variable (A : ℤ → L)

lemma double (v : Rˣ) (d : ℤ)
    (h : ∀ i, ∃ u, w.perm u (w.act (pencil k (v : R)) (A i)) = A (i+d)) (i : ℤ) :
    ∃ u, w.perm u (w.act (pencil k ((v^2 : Rˣ) : R)) (A i)) = A (i+d*2) := by
  obtain ⟨a,ha⟩ := h (i-d)
  obtain ⟨b,hb⟩ := h i
  obtain ⟨c,hc⟩ := h (i+d)
  rw [sub_add_cancel] at ha
  refine ⟨c*b, ?_⟩
  rw [show i+d*2 = i+d+d by omega, ← hc, ← hb, perm_mul, act_perm,
    ← ha, act_perm, act_perm, act_perm, ← act_mul, ← cube_pencil, act_mul, act_mul]


public theorem exact_bilateral [Nonempty L]
    (hp : ∀ u C, w.deg (w.perm u C) = w.deg C)
    (X : ℤ → System k R) (x y : ℤ → R)
    (hs : ∀ i, (X i).sub = Submodule.span k {x i, y i})
    (he : ∀ i, x i * y (i+1) = y i * x (i+1))
    (ha : ∀ i, w.act (X i) (A i) = A (i+1))
    (δ : ℝ) (hd : ∀ i, w.deg (A (i+1)) = w.deg (A i) + δ)
    (i : ℤ) :
    w.Exact (X i) (A i) (A (i+1)) := by
  obtain ⟨v,hv⟩ := bilateral_scale w.manyUnits X x y hs he
  have hb (m : ℕ) (i : ℤ) :
      ∃ u, w.perm u (w.act (pencil k ((v^(2^m:ℕ) : Rˣ) : R)) (A i)) = A (i+2^m) := by
    induction m generalizing i with
    | zero =>
      obtain ⟨u,hu⟩ := hv i
      refine ⟨u, ?_⟩
      rw [pow_zero, pow_one, ← act_single, ← act_mul, ← hu, ha, pow_zero]
    | succ m ih =>
      rw [pow_succ, pow_succ, pow_mul]
      exact w.double A _ _ ih _
  have hc (m : ℕ) (i : ℤ) : w.deg (A (i+2^m)) = w.deg (A i) + 2^m*δ := by
    induction m generalizing i with
    | zero => simpa using hd i
    | succ m ih =>
      rw [pow_succ, mul_two, ← add_assoc, ih, ih, pow_succ]
      ring
  refine ⟨(ha i).le, ?_⟩
  obtain ⟨u,hu⟩ := hv i
  rw [hu, term_mul, map_add, term_single, w.alpha_prin _ (A i), hp, sub_self,
    zero_add, term_pencil, hd, add_sub_cancel_left]
  refine tendsto_nhds_unique (w.tendsto_alpha v (A i)) ?_
  refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun m => ?_)
  obtain ⟨z,hz⟩ := hb m i
  dsimp
  rw [← act_pencil, ← hp z (w.act ..), hz, hc, add_sub_cancel_left, mul_comm,
    mul_div_cancel_right₀ _ (by positivity)]

end LatticeData
end OAI.NumberTheory.Langlands.FundamentalCurve.Trop

