module

public import OAI.NumberTheory.Langlands.CommonPower
public import OAI.NumberTheory.Langlands.WDSize
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import OAI.NumberTheory.Langlands.WDOps
public import OAI.NumberTheory.Langlands.RootsBasic

/-!
# Spectra for Weil representations

P7 independence of lifts via common powers (lem:power) and transfer
of weights and integrality.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]

namespace WeilDegree

variable (W)

/-- q^(w/2), the norm corresponding to arithmetic weight w. -/
def weightNorm (w : ℝ) : ℝ := (q W : ℝ) ^ (w / 2)

theorem one_lt_q_real : 1 < (q W : ℝ) := Nat.one_lt_cast.mpr one_lt_q

theorem q_real_pos : 0 < (q W : ℝ) := Nat.cast_pos.mpr (q_pos W)

variable (w v : ℝ)

@[simp] theorem weightNorm_zero : weightNorm W 0 = 1 := by simp [weightNorm]

theorem weightNorm_pos : 0 < weightNorm W w := Real.rpow_pos_of_pos (q_real_pos W) _

theorem weightNorm_add :
    weightNorm W (w + v) = weightNorm W w * weightNorm W v := by
  rw [weightNorm, add_div, Real.rpow_add (q_real_pos W)]
  rfl

theorem weightNorm_neg :
    weightNorm W (-w) = (weightNorm W w)⁻¹ := by
  rw [weightNorm, neg_div, Real.rpow_neg (q_real_pos W).le]
  rfl

theorem weightNorm_sub :
    weightNorm W (w - v) = weightNorm W w / weightNorm W v := by
  rw [sub_eq_add_neg, weightNorm_add, weightNorm_neg, div_eq_mul_inv]

theorem weightNorm_two_mul (z : ℤ) :
    weightNorm W (2 * z) = (q W : ℝ) ^ z := by simp [weightNorm]

theorem weightNorm_intCast_mul (z : ℤ) :
    weightNorm W (z * w) = weightNorm W w ^ z := by
  unfold weightNorm
  rw [mul_div_assoc, mul_comm, Real.rpow_mul (q_real_pos W).le, Real.rpow_intCast]

theorem weightNorm_natCast_mul (n : ℕ) :
    weightNorm W (n * w) = weightNorm W w ^ n := by
  simpa using weightNorm_intCast_mul W w n

theorem weightNorm_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    weightNorm W (∑ i ∈ S, f i) = ∏ i ∈ S, weightNorm W (f i) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert i S hi ih => rw [Finset.sum_insert hi, weightNorm_add, ih, Finset.prod_insert hi]

theorem weightNorm_strictMono : StrictMono (weightNorm W) := by
  intro a b hab
  exact Real.rpow_lt_rpow_of_exponent_lt (one_lt_q_real W) (by linarith)

variable {W w v}

@[simp] theorem weightNorm_inj : weightNorm W w = weightNorm W v ↔ w = v :=
  (weightNorm_strictMono W).injective.eq_iff

@[simp] theorem weightNorm_le : weightNorm W w ≤ weightNorm W v ↔ w ≤ v :=
  (weightNorm_strictMono W).le_iff_le

@[simp] theorem one_le_weightNorm : 1 ≤ weightNorm W w ↔ 0 ≤ w := by
  rw [← weightNorm_zero W, weightNorm_le]

variable {W' : Type} [Group W'] [TopologicalSpace W'] [WeilDegree W']
  {f : W →* W'} (hf : Compatible f) (w : ℝ)

theorem Compatible.weightNorm_eq :
    weightNorm W w = weightNorm W' (hf.d * w) := by
  unfold weightNorm
  rw [hf.q_eq, Nat.cast_pow, mul_div_assoc, Real.rpow_natCast_mul (q_real_pos _).le]

include hf in
theorem Compatible.weightNorm_deg (g : W) :
    weightNorm W (deg g * w) = weightNorm W' (deg (f g) * w) := by
  rw [hf.weightNorm_eq, hf.deg_eq, Int.cast_mul, Int.cast_natCast, mul_assoc]

end WeilDegree

omit [CharZero k] in
theorem Scale.of_zpow (s : Scale k) {x : k} {r : ℝ} {z : ℤ}
    (hz : z ≠ 0) (hr : 0 ≤ r) (h : s.hasNorm (x ^ z) (r ^ z)) :
    s.hasNorm x r := by
  cases z with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast] at hz h
    rw [zpow_natCast, zpow_natCast] at h
    exact s.of_pow (by omega) hr h
  | negSucc n =>
    apply s.of_pow (Nat.succ_pos n) hr
    simpa only [zpow_negSucc, inv_inv] using s.inv h

omit [CharZero k] in
theorem Scale.unique_weight (s : Scale k) (W : Type) [Group W] [TopologicalSpace W]
    [WeilDegree W] {x : k} {w v : ℝ} (h : s.hasNorm x (weightNorm W w))
    (h' : s.hasNorm x (weightNorm W v)) : w = v :=
  weightNorm_inj.mp (s.unique h h')

omit [CharZero k] in
theorem Scale.weightNorm_q (s : Scale k) (W : Type) [Group W] [TopologicalSpace W]
    [WeilDegree W] (z : ℤ) : s.hasNorm ((q W : k) ^ z) (weightNorm W (2 * z)) := by
  rw [weightNorm_two_mul]
  exact s.zpow (s.natCast _) _

namespace FRep

variable [IsAlgClosed k] (X : FRep k W)

omit [CharZero k] in
theorem roots_unram (a : kˣ) (g : W) :
    (X.unram a).roots g = (X.roots g).map ((a : k) ^ deg g * ·) :=
  X.roots_twist g _

theorem roots_tateWeil (b : ℤ) (g : W) :
    (X.tateWeil b).roots g = (X.roots g).map ((q W : k) ^ (deg g * b) * ·) := by
  rw [tateWeil, roots_unram, Units.val_zpow_eq_zpow_val, mul_comm (deg g), zpow_mul]
  rfl

theorem mem_roots_tateWeil_iff (b : ℤ) (g : W) (x : k) :
    (q W : k) ^ (deg g * b) * x ∈ (X.tateWeil b).roots g ↔ x ∈ X.roots g := by
  rw [roots_tateWeil, Multiset.mem_map]
  have hn : (q W : k) ^ (deg g * b) ≠ 0 := zpow_ne_zero _ (cast_q_ne_zero W)
  simp [mul_right_inj' hn]

namespace OpenKer

variable {X} (h : X.OpenKer)

include h
variable {g t : W} {x : k}
section
omit [CharZero k]

theorem roots_common_power :
    ∃ n : ℕ, 0 < n ∧ ∀ g t : W,
      (X.roots g).map (· ^ (deg t * n)) = (X.roots t).map (· ^ (deg g * n)) := by
  obtain ⟨n, hn, he⟩ := h.exists_power
  refine ⟨n, hn, fun g t => ?_⟩
  rw [← roots_zpow, ← roots_zpow, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
  unfold roots charpoly
  rw [map_pow, map_pow, he _ (t ^ deg g) (by simp [mul_comm])]

theorem exists_root_common_power (hx : x ∈ X.roots g) (t : W) :
    ∃ y ∈ X.roots t, ∃ n : ℕ, 0 < n ∧ x ^ (deg t * n) = y ^ (deg g * n) := by
  obtain ⟨n, hn, he⟩ := h.roots_common_power
  have hx' : x ^ (deg t * n) ∈ (X.roots t).map (· ^ (deg g * n)) := by
    rw [← he g t]
    exact Multiset.mem_map.mpr ⟨x, hx, rfl⟩
  obtain ⟨y, hy, he⟩ := Multiset.mem_map.mp hx'
  exact ⟨y, hy, n, hn, he.symm⟩

/-- For each root at g, there is a root at t of nonzero degree such
that any weight of the latter is also a weight (normalized) of the former. -/
theorem exists_root_weight (hx : x ∈ X.roots g) (ht : deg t ≠ 0) :
    ∃ y ∈ X.roots t, ∀ (s : Scale k) (w : ℝ),
      s.hasNorm y (weightNorm W (deg t * w)) →
      s.hasNorm x (weightNorm W (deg g * w)) := by
  obtain ⟨y, hy, n, hn, he⟩ := h.exists_root_common_power hx t
  refine ⟨y, hy, fun s w hw =>
    s.of_zpow (mul_ne_zero ht (Int.natCast_pos.mpr hn).ne') (weightNorm_pos ..).le ?_⟩
  rw [he]
  convert s.zpow hw (deg g * n) using 1
  simp only [← weightNorm_intCast_mul, Int.cast_mul]
  ring_nf

/-- Transfer integrality of all eigenvalues. -/
theorem isIntegral_roots {R : Type*} [CommRing R] [Algebra R k]
    (ht : 0 < deg t) (hint : ∀ y ∈ X.roots t, IsIntegral R y)
    (hg : 0 ≤ deg g) :
    ∀ x ∈ X.roots g, IsIntegral R x := by
  intro x hx
  obtain ⟨y, hy, n, hn, he⟩ := h.exists_root_common_power hx t
  lift deg t to ℕ using ht.le with a
  lift deg g to ℕ using hg with b
  rw [← Int.natCast_mul, ← Int.natCast_mul, zpow_natCast, zpow_natCast] at he
  apply IsIntegral.of_pow (Nat.mul_pos (Int.natCast_pos.mp ht) hn)
  rw [he]
  exact (hint y hy).pow _

end

theorem allNormLe_roots (ht : 0 < deg t) {w : ℝ}
    (hw : ∀ y ∈ X.roots t, AllNormLe y (weightNorm W (deg t * w)))
    (hg : 0 ≤ deg g) :
    ∀ x ∈ X.roots g, AllNormLe x (weightNorm W (deg g * w)) := by
  intro x hx
  obtain ⟨y, hy, n, hn, he⟩ := h.exists_root_common_power hx t
  lift deg t to ℕ using ht.le with a
  lift deg g to ℕ using hg with b
  rw [← Int.natCast_mul, ← Int.natCast_mul, zpow_natCast, zpow_natCast] at he
  apply AllNormLe.of_pow (Nat.mul_pos (Int.natCast_pos.mp ht) hn) (weightNorm_pos ..).le
  rw [he]
  convert (hw y hy).pow (b * n) using 1
  simp only [← weightNorm_natCast_mul, Int.cast_natCast, Nat.cast_mul]
  ring_nf

end OpenKer
end FRep
end OAI.NumberTheory.Langlands
