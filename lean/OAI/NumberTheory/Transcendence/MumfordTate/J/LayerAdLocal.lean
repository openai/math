module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.LayerAd
import Mathlib.LinearAlgebra.Dual.Lemmas


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open scoped Matrix.Norms.Elementwise MatrixUltra
open Matrix Topology Filter

variable (p : Nat.Primes) {n : Type} [Fintype n] [DecidableEq n]

namespace Layer
namespace AdLocal

open Depth

variable {K : Type} [NontriviallyNormedField K]
variable (f : ℚ_[p] →+* K) (hf : Isometry f)

def op : GL n ℤ_[p] →* Module.End K (Matrix n n K) :=
  adj.comp (GeneralLinearGroup.map (f.comp PadicInt.Coe.ringHom))

local notation "u" => f (uniformizer p)
local notation "Mtx" => Matrix n n K

def dev (a : ℕ) (x : GL n ℤ_[p]) : Module.End K Mtx :=
  u⁻¹ ^ a • (op p f x - 1)

variable {a : ℕ} {x : GL n ℤ_[p]}

theorem dev_apply (Y : Mtx) :
    dev p f a x Y = u⁻¹ ^ a • (op p f x Y - Y) := rfl

theorem dev_slope (Y : Mtx) :
    dev p f a x Y =
      (f.mapMatrix (slope p a x) * Y - Y * f.mapMatrix (slope p a x)) *
        f.mapMatrix (mat p x⁻¹) := by
  have h (c : ℚ_[p]) (X : Matrix n n ℚ_[p]) :
      f.mapMatrix (c • X) = f c • f.mapMatrix X :=
    Matrix.ext (fun _ _ => map_mul f _ _)
  rw [slope, h, map_pow, map_inv₀, map_sub, map_one, smul_mul_assoc, mul_smul_comm,
    ← smul_sub, smul_mul_assoc, dev_apply, op, MonoidHom.comp_apply, adj_sub]
  rfl

theorem unscale (Y : Mtx) :
    u ^ a • dev p f a x Y = op p f x Y - Y := by
  rw [dev_apply, inv_pow, smul_inv_smul₀ (pow_ne_zero _ ((map_ne_zero f).mpr (dne p)))]

theorem dev_pow (Y : Mtx) (m : ℕ) :
    dev p f a (x^m) Y =
      ∑ i ∈ Finset.range m, dev p f a x (op p f (x^i) Y) := by
  induction m with
  | zero => simp [dev_apply]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih, add_comm (dev p f _ _ _), dev_apply, dev_apply, dev_apply,
      ← smul_add, sub_add_sub_cancel, pow_succ', map_mul, Module.End.mul_apply]

theorem dev_step (Y : Mtx) :
    u • (dev p f (a+1) (x ^ p.val) Y - dev p f a x Y) =
      ∑ i ∈ Finset.range p.val, u ^ a • dev p f a x (dev p f a (x^i) Y) := by
  have h : u • dev p f (a+1) (x ^ p.val) Y = dev p f a (x ^ p.val) Y := by
    rw [dev_apply, dev_apply, smul_smul, pow_succ',
      mul_inv_cancel_left₀ ((map_ne_zero f).mpr (dne p))]
  simp_rw [← map_smul (dev p f a x), unscale, map_sub (dev p f a x)]
  rw [Finset.sum_sub_distrib, ← dev_pow, smul_sub, h, Finset.sum_const, Finset.card_range,
    show u = (p.val : K) from map_natCast f _, Nat.cast_smul_eq_nsmul]

include hf

theorem norm_le {X : Matrix n n ℚ_[p]} (h : ‖X‖ ≤ 1) : ‖f.mapMatrix X‖ ≤ 1 :=
  (Matrix.norm_le_iff zero_le_one).mpr fun i j =>
    (hf.norm_map_of_map_zero (map_zero f) (X i j)).trans_le
      ((Matrix.norm_le_iff zero_le_one).mp h i j)

variable [IsUltrametricDist K]

theorem dev_norm (hx : x ∈ depth p n a) (Y : Mtx) :
    ‖dev p f a x Y‖ ≤ ‖Y‖ := by
  rw [dev_slope]
  have h := norm_le p f hf ((depth_iff_slope ..).mp hx)
  refine (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (norm_le p f hf (norm_mat_le ..))).trans ?_)
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
  · exact (norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) h)
  · rw [norm_neg]
    exact (norm_mul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) h)

theorem dev_limit (hx : x ∈ depth p n a) (ha : 2 ≤ a)
    {H : Subgroup (GL n ℤ_[p])} (hxH : x ∈ H) (Y : Mtx) :
    ∃ X ∈ space p H, Tendsto (fun k => dev p f (a+k) (x ^ p.val ^ k) Y) atTop
      (𝓝 (f.mapMatrix X * Y - Y * f.mapMatrix X)) := by
  obtain ⟨A,hA⟩ := (depth_iff_exists p).mp hx
  obtain ⟨B,_,ht⟩ := lift_limit p hA (deep p ha)
  refine ⟨_,limit_mem p hxH ht, ?_⟩
  have tx : Tendsto (fun k : ℕ => (x ^ p.val ^ k)⁻¹) atTop (𝓝 1) := by
    refine (depth_basis p n).tendsto_right_iff.mpr (fun b _ => ?_)
    filter_upwards [eventually_ge_atTop b] with k hk
    exact (depth p n b).inv_mem
      (depth_anti p n (show b ≤ a+k by omega) (depth_pow p (by omega) hx k))
  have cf : Continuous (f.mapMatrix (m := n)) :=
    continuous_matrix (fun i j => hf.continuous.comp (continuous_id.matrix_elem i j))
  have ti := ((cf.comp (mat_continuous p)).tendsto _).comp tx
  rw [Function.comp_apply, map_one, map_one] at ti
  have ts := (cf.tendsto _).comp ht
  have t := ((ts.mul_const Y).sub (ts.const_mul Y)).mul ti
  rw [mul_one] at t
  simp only [dev_slope]
  exact t

variable (H : Subgroup (GL n ℤ_[p])) (L : Submodule K (Matrix n n K))
variable (φ : Matrix n n K →L[K] K)
variable (hl : ∀ y ∈ H, ∀ Y ∈ L, op p f y Y ∈ L)
variable (hφ : ∀ X ∈ space p H, ∀ Y ∈ L, φ (f.mapMatrix X * Y - Y * f.mapMatrix X) = 0)

def Bound (c : ℝ) : Prop :=
  ∀ (a : ℕ), 2 ≤ a → ∀ x ∈ H, x ∈ depth p n a →
    ∀ Y ∈ L, ‖φ (dev p f a x Y)‖ ≤ c * ‖Y‖

include hl

theorem step {c} (hc : 0 ≤ c) (hb : Bound p f H L φ c)
    (ha : 2 ≤ a) (hx : x ∈ H) (hd : x ∈ depth p n a) (Y : Mtx) (hy : Y ∈ L) :
    dist (φ (dev p f a x Y)) (φ (dev p f (a+1) (x ^ p.val) Y)) ≤
      r p * c * ‖Y‖ := by
  have hn : ‖u‖ = r p := hf.norm_map_of_map_zero (map_zero f) _
  have hr := r_pos p
  rw [dist_comm, dist_eq_norm, ← mul_le_mul_iff_right₀ (show 0 < ‖u‖ by rwa [hn]),
    ← norm_smul, ← map_sub, ← map_smul, dev_step, map_sum, hn]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro i _
  rw [map_smul, norm_smul, norm_pow, hn, mul_assoc (r p) c, ← mul_assoc (r p), ← pow_two]
  have hv : dev p f a (x^i) Y ∈ L :=
    L.smul_mem _ (L.sub_mem (hl _ (H.pow_mem hx _) _ hy) hy)
  exact mul_le_mul (pow_mono p ha)
    ((hb _ ha _ hx hd _ hv).trans
      (mul_le_mul_of_nonneg_left (dev_norm p f hf ((depth _ _ _).pow_mem hd _) Y) hc))
    (norm_nonneg _) (sq_nonneg _)

include hφ

theorem improve {c} (hc : 0 ≤ c) (hb : Bound p f H L φ c) :
    Bound p f H L φ (r p * c) := by
  intro a ha x hx hd Y hy
  obtain ⟨X,hX,ht⟩ := dev_limit p f hf hd ha hx Y
  have t := (φ.continuous.tendsto _).comp ht
  rw [hφ _ hX _ hy] at t
  rw [← dist_zero_right]
  apply le_of_tendsto' (tendsto_const_nhds.dist t)
  intro k
  simp only [Function.comp_apply]
  induction k with
  | zero =>
    rw [Nat.add_zero, pow_zero, pow_one, dist_self]
    have := r_pos p
    positivity
  | succ k ih =>
    refine (dist_triangle_max ..).trans (max_le ih ?_)
    rw [pow_succ, pow_mul]
    exact step p f hf H L φ hl hc hb (a := a+k) (by omega) (H.pow_mem hx _)
      (depth_pow p (by omega) hd k) Y hy

theorem vanishes (hx : x ∈ H) (hd : x ∈ depth p n 2)
    (Y : Mtx) (hy : Y ∈ L) : φ (op p f x Y - Y) = 0 := by
  obtain ⟨C,hC,hφC⟩ := φ.bound
  have hb (k : ℕ) : Bound p f H L φ (r p ^ k * C) := by
    induction k with
    | zero =>
      intro a _ x _ hd Y _
      rw [pow_zero, one_mul]
      exact (hφC _).trans (mul_le_mul_of_nonneg_left (dev_norm p f hf hd _) hC.le)
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      have := r_pos p
      exact improve p f hf H L φ hl hφ (by positivity) ih
  have t := ((decay p).mul_const C).mul_const ‖Y‖
  rw [zero_mul, zero_mul] at t
  have e : φ (dev p f 2 x Y) = 0 :=
    norm_le_zero_iff.mp (ge_of_tendsto' t fun k => hb k 2 le_rfl _ hx hd _ hy)
  rw [← unscale p f (a := 2), map_smul, e, smul_zero]

omit hf hl hφ

omit [IsUltrametricDist K] in
theorem cont (g : Module.Dual K Mtx) : Continuous g := by
  have h : ⇑g = fun Y : Mtx => ∑ i, ∑ j, Y i j • g (single i j 1) := by
    funext Y
    simp only [← map_smul, smul_single, smul_eq_mul _ (1 : K), mul_one, ← map_sum,
      ← Matrix.matrix_eq_sum_single]
  rw [h]
  fun_prop

include hf hl

theorem adj_trivial (W : Submodule K Mtx)
    (hW : ∀ X ∈ space p H, ∀ Y ∈ L, f.mapMatrix X * Y - Y * f.mapMatrix X ∈ W)
    (hx : x ∈ H) (hd : x ∈ depth p n 2)
    (Y : Mtx) (hy : Y ∈ L) :
    adj (GeneralLinearGroup.map (f.comp PadicInt.Coe.ringHom) x) Y - Y ∈ W := by
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := W),
    Submodule.mem_dualCoannihilator]
  intro g hg
  exact vanishes p f hf H L ⟨g,cont g⟩ hl
    (fun _ ha _ hb => (Submodule.mem_dualAnnihilator g).mp hg _ (hW _ ha _ hb)) hx hd Y hy

end AdLocal
end Layer
end OAI.NumberTheory.Transcendence.MumfordTate.J
