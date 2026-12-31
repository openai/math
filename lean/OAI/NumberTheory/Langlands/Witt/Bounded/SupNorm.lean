module

public import OAI.NumberTheory.Langlands.Witt.Bounded
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import OAI.NumberTheory.Langlands.Witt.Laurent.Carry
import OAI.NumberTheory.Langlands.Witt.Bounded.GaussPower

/-!
# The supremum norm on bounded Laurent expansions

Outside this file, use `open scoped OAI.NumberTheory.Langlands.Witt.Bounded.SupNorm` to access
the norm given by the supremum of the norms of the digits.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Witt.Bounded
open Filter Topology

variable {p : ℕ} [Fact p.Prime]
variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [NormOneClass R]
  [NormPowClass R] [CharP R p] [PerfectRing R p]

private lemma bdd (x : Bounded p R) : BddAbove (Set.range (fun i => ‖x.digit i‖)) :=
  let ⟨_, h⟩ := x.digit_bounded
  ⟨_, Set.forall_mem_range.mpr h⟩

private def N (x : Bounded p R) := ⨆ i, ‖x.digit i‖

private lemma leN (x : Bounded p R) (i : ℤ) : ‖x.digit i‖ ≤ N x :=
  le_ciSup (bdd x) i

private lemma nn (x : Bounded p R) : 0 ≤ N x :=
  (norm_nonneg _).trans (leN x 0)

private lemma nadd (x y : Bounded p R) : N (x + y) ≤ max (N x) (N y) := by
  apply ciSup_le; intro i
  rw [digit, map_add]
  exact Laurent.digit_add_le
    (fun j => le_max_of_le_left (leN x j)) (fun j => le_max_of_le_right (leN y j)) i

private lemma nneg (x : Bounded p R) : N (-x) ≤ N x := by
  apply ciSup_le; intro i
  rw [digit, map_neg]
  exact Laurent.digit_neg_le (leN x) i

/-- The supremum norm. -/
public def supNorm : RingNorm (Bounded p R) where
  toFun := N
  map_zero' := by simp [N]
  add_le' x y := (nadd x y).trans (max_le (le_add_of_nonneg_right (nn _))
    (le_add_of_nonneg_left (nn _)))
  neg' x := le_antisymm (nneg _) (by simpa using nneg (-x))
  mul_le' x y := by
    apply ciSup_le; intro i
    rw [digit, map_mul]
    exact Laurent.digit_mul_le (leN x) (leN y) i
  eq_zero_of_map_eq_zero' x h := ext_digit fun i => by
    rw [digit_zero]
    exact norm_le_zero_iff.mp ((leN x i).trans h.le)

public section
namespace SupNorm

scoped instance : NormedCommRing (Bounded p R) where
  __ := (supNorm (p := p) (R := R)).toNormedRing
  mul_comm := mul_comm

end SupNorm
open scoped SupNorm

namespace SupNorm
scoped instance : IsUltrametricDist (Bounded p R) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm nadd
end SupNorm

lemma norm_eq_iSup (x : Bounded p R) : ‖x‖ = ⨆ i, ‖x.digit i‖ := by
  change N x = _; unfold N; exact le_antisymm le_rfl le_rfl

lemma norm_le {x : Bounded p R} {c : ℝ} :
    ‖x‖ ≤ c ↔ ∀ i, ‖x.digit i‖ ≤ c :=
  ciSup_le_iff (bdd x)

lemma norm_digit_le (x : Bounded p R) (i : ℤ) : ‖x.digit i‖ ≤ ‖x‖ := leN x i


@[simp] lemma norm_teich (x : R) : ‖teich p x‖ = ‖x‖ := by
  apply le_antisymm
  · rw [norm_le]; intro i; rw [digit_teich]; split <;> simp
  · simpa using (teich p x).norm_digit_le 0

namespace SupNorm
scoped instance : NormOneClass (Bounded p R) :=
  ⟨by simpa using norm_teich (p := p) (1 : R)⟩
end SupNorm

lemma norm_le_one_iff (x : Bounded p R) : ‖x‖ ≤ 1 ↔ ∃ y, of y = x :=
  norm_le.trans (exists_of_iff x).symm

lemma norm_of_le_one (x : Laurent p (unitBall R)) : ‖of x‖ ≤ 1 :=
  (norm_le_one_iff _).mpr ⟨_, rfl⟩

lemma tendsto_gauss_atTop (x : Bounded p R) :
    Tendsto (fun s : ℝ => x.gauss s ^ s⁻¹) atTop (𝓝 ‖x‖) := by
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp' := zero_lt_one.trans hp
  have ht (i : ℤ) (a : ℝ) : Tendsto (fun s : ℝ => ((p : ℝ)^(-i))^s⁻¹ * a) atTop (𝓝 a) := by
    simpa using ((tendsto_const_nhds (x := (p : ℝ)^(-i))).rpow tendsto_inv_atTop_zero
      (.inl (zpow_pos hp' _).ne')).mul_const a
  rw [tendsto_order]
  constructor
  · intro b hb
    obtain ⟨i, hi⟩ := (lt_ciSup_iff (bdd x)).mp hb
    filter_upwards [(ht i _).eventually (lt_mem_nhds hi), eventually_gt_atTop 0] with s hs hs'
    apply hs.trans_le
    have h := Real.rpow_le_rpow (weight_nonneg s x i) (weight_le_gauss hs' x i)
      (inv_nonneg.mpr hs'.le)
    rwa [weight, Real.mul_rpow (by positivity) (by positivity),
      Real.rpow_rpow_inv (norm_nonneg _) hs'.ne'] at h
  · intro b hb
    obtain ⟨i, hi⟩ := x.eventually_digit_zero
    filter_upwards [(ht i _).eventually (gt_mem_nhds hb), eventually_gt_atTop 0] with s hs hs'
    refine lt_of_le_of_lt ?_ hs
    have h : x.gauss s ≤ (p : ℝ)^(-i) * ‖x‖^s := by
      apply gauss_le; intro j; unfold weight
      rcases lt_or_ge j i with hj|hj
      · rw [hi j hj, norm_zero, Real.zero_rpow hs'.ne', mul_zero]; positivity
      · exact mul_le_mul ((zpow_right_strictMono₀ hp).monotone (neg_le_neg hj))
          (Real.rpow_le_rpow (norm_nonneg _) (x.norm_digit_le j) hs'.le)
          (by positivity) (by positivity)
    have h' := Real.rpow_le_rpow (gauss_nonneg hs' x) h (inv_nonneg.mpr hs'.le)
    rwa [Real.mul_rpow (by positivity) (by positivity),
      Real.rpow_rpow_inv (norm_nonneg _) hs'.ne'] at h'

namespace SupNorm
scoped instance : NormPowClass (Bounded p R) where
  norm_pow_eq x n := by
    apply tendsto_nhds_unique (tendsto_gauss_atTop _)
    apply ((tendsto_gauss_atTop x).pow n).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [gauss_pow hs, Real.rpow_pow_comm (gauss_nonneg hs _)]
end SupNorm

lemma norm_mul_of_digit_mul (x y : Bounded p R)
    (h : ∀ i j, ‖x.digit i * y.digit j‖ = ‖x.digit i‖ * ‖y.digit j‖) :
    ‖x*y‖ = ‖x‖ * ‖y‖ := by
  apply tendsto_nhds_unique (tendsto_gauss_atTop _)
  apply ((tendsto_gauss_atTop x).mul (tendsto_gauss_atTop y)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  rw [gauss_mul_of_digit_mul hs x y h, Real.mul_rpow (gauss_nonneg hs _) (gauss_nonneg hs _)]

namespace SupNorm
scoped instance [NormMulClass R] : NormMulClass (Bounded p R) :=
  ⟨fun x y => norm_mul_of_digit_mul x y fun _ _ => norm_mul _ _⟩
end SupNorm

variable {S : Type*} [NormedCommRing S] [IsUltrametricDist S] [NormOneClass S]
  [NormPowClass S] [CharP S p] [PerfectRing S p]
variable {c : ℝ} (hc : 0 < c)

lemma norm_transport_le (f : R →+* S) (hf : ∀ x, ‖f x‖ ≤ ‖x‖^c) (x : Bounded p R) :
    ‖transport p hc f hf x‖ ≤ ‖x‖^c := by
  rw [norm_le]; intro i; rw [digit_transport]
  exact (hf _).trans <| Real.rpow_le_rpow (norm_nonneg _) (x.norm_digit_le i) hc.le

lemma norm_le_of_transport {ι : Type*} (f : ι → (R →+* S))
    (hf : ∀ i x, ‖f i x‖ ≤ ‖x‖^c)
    (h : ∀ x b, (∀ i, ‖f i x‖ ≤ b) → ‖x‖^c ≤ b)
    (x : Bounded p R) (b : ℝ) (hx : ∀ i, ‖transport p hc (f i) (hf i) x‖ ≤ b) :
    ‖x‖ ^ c ≤ b := by
  have hd (j : ℤ) : ‖x.digit j‖ ^ c ≤ b :=
    h _ _ fun i => by simpa using norm_le.mp (hx i) j
  have hb : 0 ≤ b := (Real.rpow_nonneg (norm_nonneg _) c).trans (hd 0)
  have : ‖x‖ ≤ b^c⁻¹ := by
    rw [norm_le]; intro i
    simpa only [Real.rpow_rpow_inv (norm_nonneg _) hc.ne'] using
      Real.rpow_le_rpow (by positivity) (hd i) (inv_nonneg.mpr hc.le)
  exact (Real.rpow_le_rpow (norm_nonneg _) this hc.le).trans
    (Real.rpow_inv_rpow hb hc.ne').le

end
end OAI.NumberTheory.Langlands.Witt.Bounded
