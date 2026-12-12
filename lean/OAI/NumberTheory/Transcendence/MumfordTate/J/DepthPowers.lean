module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.DepthReduction

/-!
# Powering through the layers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open scoped Matrix.Norms.Elementwise MatrixUltra
open Matrix Topology Filter

variable (p : Nat.Primes) {n : Type} [Fintype n] [DecidableEq n]

namespace Depth

section

variable {R S : Type*} [Ring R] [Ring S]

/-- The integral polynomial `( (1+x)^p - 1 - x^p ) / (px)`. -/
def corr (x : R) :=
  ∑ k ∈ Finset.Ioo 0 p.val, x ^ (k - 1) * ↑(p.val.choose k / p.val)

theorem add_pow (x : R) :
    (x + 1) ^ p.val = x ^ p.val + 1 + p.val * x * corr p x := by
  rw [(Commute.one_right x).add_pow_prime_eq p.prop]
  simp only [one_pow, mul_one, corr]

theorem map_corr (f : R →+* S) (x : R) : f (corr p x) = corr p (f x) := by
  simp [corr]

theorem mul_corr (x y : R) (h : y * x = 0) : y * corr p x = y := by
  rw [corr, Finset.mul_sum, Finset.sum_eq_single_of_mem 1
    (Finset.mem_Ioo.mpr ⟨Nat.zero_lt_one, p.prop.one_lt⟩)]
  · rw [Nat.choose_one_right, Nat.div_self p.prop.pos]; simp
  intro k hk hk₁
  have := (Finset.mem_Ioo.mp hk).1
  rw [show k-1 = (k-2)+1 by omega, pow_succ', ← mul_assoc, ← mul_assoc, h]
  simp

theorem corr_zero : corr p (0 : R) = 1 := by simpa using mul_corr p (0 : R) 1 (by simp)

end

variable {x y : GL n ℤ_[p]} {A B : Matrix n n ℤ_[p]} {a : ℕ}

/-- A witness for layer membership, including an integral lift of the
layer vector. -/
def HasSlope (a : ℕ) (x : GL n ℤ_[p]) (A : Matrix n n ℤ_[p]) : Prop :=
  valMat p A = slope p a x

theorem depth_iff_exists : x ∈ depth p n a ↔ ∃ A, HasSlope p a x A := by
  rw [depth_iff_slope]
  refine ⟨valMat_surj p, ?_⟩
  rintro ⟨A, (h : valMat p _ = _)⟩
  exact h ▸ norm_valMat p A

theorem valMat_injective : Function.Injective (valMat (n := n) p) :=
  Matrix.map_injective fun _ _ h => PadicInt.ext h

theorem scal_mul (a : ℕ) (X : Matrix n n ℚ_[p]) :
    p.val ^ a * X = uniformizer p ^ a • X := by
  rw [← Nat.cast_pow, ← nsmul_eq_mul, uniformizer, ← Nat.cast_pow,
    Nat.cast_smul_eq_nsmul]

theorem slope_eq_iff : HasSlope p a x A ↔ x.val = p.val ^ a * A + 1 := by
  rw [← sub_eq_iff_eq_add, ← (valMat_injective p).eq_iff, map_sub, map_mul,
    map_pow, map_natCast, map_one, scal_mul]
  change _ ↔ mat p x - 1 = _
  rw [← recover p a x, smul_right_inj (pow_ne_zero _ (dne p))]
  exact eq_comm

namespace HasSlope

variable {p}

theorem mem (h : HasSlope p a x A) : x ∈ depth p n a :=
  (depth_iff_exists p).mpr ⟨_,h⟩


theorem eqn (h : HasSlope p a x A) : valMat p A = slope p a x := h

theorem one : HasSlope p a (1 : GL n ℤ_[p]) 0 := by
  simp [HasSlope, slope_one]

theorem mul (h : HasSlope p a x A) (g : HasSlope p a y B) :
    HasSlope p a (x*y) (A * y.val + B) := by
  rw [HasSlope, slope_mul, map_add, map_mul, h.eqn, g.eqn]
  rfl

theorem conj (h : HasSlope p a x A) (g : GL n ℤ_[p]) :
    HasSlope p a (g * x * g⁻¹) (g.val * A * (g⁻¹).val) := by
  rw [HasSlope, slope_conj, map_mul, map_mul, h.eqn]
  rfl

theorem red_iff (h : HasSlope p a x A) (g : HasSlope p a y B) :
    red p A = red p B ↔ redPow p (a+1) x = redPow p (a+1) y := by
  rw [redPow_eq_iff, red_eq_iff, small_iff, h.eqn, g.eqn,
    ← sub_sub_sub_cancel_right (mat p x) _ (1 : Matrix n n ℚ_[p]),
    ← recover p a x, ← recover p a y, ← smul_sub, norm_smul, norm_pow, pow_succ]
  exact (mul_le_mul_iff_right₀ (pow_pos (r_pos p) a)).symm

end HasSlope

theorem cast_zero : (p.val : Matrix n n (F p)) = 0 := by
  rw [← map_natCast (algebraMap (F p) _), CharP.cast_eq_zero, map_zero]

theorem HasSlope.red_one {p : Nat.Primes} {x : GL n ℤ_[p]} {A} (h : HasSlope p a x A) (ha : 1 ≤ a) :
    red p x.val = 1 := by
  rw [(slope_eq_iff p).mp h, map_add, map_one, map_mul, map_pow,
    map_natCast, cast_zero, zero_pow (by omega), zero_mul, zero_add]

end Depth

/-- A depth where the powering injects layers into succeeding layers
(`a ≥ 2`, or `a ≥ 1` when p odd). -/
def Deep (a : ℕ) : Prop := 2 ≤ a ∨ (1 ≤ a ∧ 3 ≤ p.val)

theorem deep {a} (ha : 2 ≤ a) : Deep p a := Or.inl ha

namespace Deep

variable {p} {a b : ℕ}

theorem pos (h : Deep p a) : 1 ≤ a := by unfold Deep at h; omega

theorem mono (h : Deep p a) (hl : a ≤ b) : Deep p b := by unfold Deep at *; omega

theorem gap (h : Deep p a) : a+2 ≤ a*p.val := by
  rcases h with h | ⟨ha,hp⟩
  · exact (show a+2 ≤ a*2 by omega).trans (Nat.mul_le_mul_left _ p.prop.two_le)
  · exact (show a+2 ≤ a*3 by omega).trans (Nat.mul_le_mul_left _ hp)

end Deep

namespace Depth

variable {p} {a : ℕ} {x : GL n ℤ_[p]} {A : Matrix n n ℤ_[p]}

theorem HasSlope.step (h : HasSlope p a x A) (ha : 1 ≤ a) :
    ∃ B, HasSlope p (a+1) (x ^ p.val) B ∧ (Deep p a → red p B = red p A) := by
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (show a+1 ≤ a*p.val from
    (show a+1 ≤ a*2 by omega).trans (Nat.mul_le_mul_left _ p.prop.two_le))
  refine ⟨p.val ^ b * A ^ p.val + A * corr p (p.val ^ a * A), ?_, ?_⟩
  · rw [slope_eq_iff, Units.val_pow_eq_pow_val, (slope_eq_iff p).mp h,
      add_pow, ((Nat.cast_commute p.val A).pow_left a).mul_pow,
      ← pow_mul, hb, pow_add _ (a+1) b, mul_add]
    rw [add_right_comm _ 1, ← mul_assoc (p.val : Matrix n n ℤ_[p]) (_ ^ a),
      ← pow_succ']
    simp only [mul_assoc]
  · intro hd
    have : b ≠ 0 := by have := hd.gap; omega
    simp only [map_add, map_mul, map_pow, map_natCast, map_corr, cast_zero,
      zero_pow this, zero_pow (show a ≠ 0 by omega), zero_mul,
      corr_zero, zero_add, mul_one]

end Depth

variable {a b : ℕ} {x : GL n ℤ_[p]}

theorem depth_step (ha : 1 ≤ a) (h : x ∈ depth p n a) :
    x ^ p.val ∈ depth p n (a+1) := by
  obtain ⟨A,hA⟩ := (Depth.depth_iff_exists p).mp h
  obtain ⟨B,hB,_⟩ := hA.step ha
  exact hB.mem

theorem depth_pow (ha : 1 ≤ a) (h : x ∈ depth p n a) (b : ℕ) :
    x ^ (p.val ^ b) ∈ depth p n (a+b) := by
  induction b with
  | zero => simpa
  | succ b ih => rw [pow_succ, pow_mul]; exact depth_step p (a := a+b) (by omega) ih

namespace Depth

theorem step_dist (h : x ∈ depth p n a) :
    dist (slope p (a+1) (x ^ p.val)) (slope p a x) ≤ (r p)⁻¹ * r p ^ a := by
  rw [dist_eq_norm, slope_add_left, pow_one]
  rw [← inv_smul_smul₀ (dne p) (slope p a x), ← smul_sub, norm_smul, norm_inv]
  refine mul_le_mul_of_nonneg_left ((slope_pow_close ..).trans ?_) (by positivity)
  have hs := (depth_iff_slope ..).mp h
  have := r_pos p
  exact (mul_le_of_le_one_left (by positivity) hs).trans (mul_le_of_le_one_right (by positivity) hs)

/-- Powering up lifts a layer witness to a limiting slope, preserving
the layer vector. -/
theorem lift_limit {A} (h : HasSlope p a x A) (ha : Deep p a) :
    ∃ B, red p B = red p A ∧ Tendsto
      (fun k => slope p (a+k) (x ^ (p.val ^ k))) atTop (𝓝 (valMat p B)) := by
  have hmem (k) := depth_pow p ha.pos h.mem k
  have : CompleteSpace (Matrix n n ℚ_[p]) :=
    inferInstanceAs (CompleteSpace (n → n → ℚ_[p]))
  have hc : CauchySeq (fun k => slope p (a+k) (x ^ (p.val ^ k))) := by
    apply cauchySeq_of_le_geometric (r p) ((r p)⁻¹ * r p ^ a) (r_lt p)
    intro k
    rw [dist_comm, mul_assoc, ← pow_add, pow_succ, pow_mul]
    exact step_dist p (hmem k)
  obtain ⟨X,hX⟩ := cauchySeq_tendsto_of_complete hc
  obtain ⟨B,rfl⟩ := valMat_surj p (X := X) (le_of_tendsto' hX.norm fun k =>
    (depth_iff_slope ..).mp (hmem k))
  refine ⟨B, (red_eq_iff p).mpr ((small_iff p).mpr ?_), hX⟩
  apply le_of_tendsto' (hX.sub_const _).norm
  intro k
  suffices ∃ C, HasSlope p (a+k) (x ^ (p.val ^ k)) C ∧ red p C = red p A by
    obtain ⟨C,hC,e⟩ := this
    rw [← hC.eqn, ← small_iff, ← red_eq_iff, e]
  induction k with
  | zero => exact ⟨A, by simpa, rfl⟩
  | succ k ih =>
    obtain ⟨C,hC,e⟩ := ih
    have hd : Deep p (a+k) := ha.mono (by omega)
    obtain ⟨D,hD,e'⟩ := hC.step hd.pos
    rw [pow_succ, pow_mul]
    exact ⟨D,hD,(e' hd).trans e⟩

theorem limit_mem {H : Subgroup (GL n ℤ_[p])} (hx : x ∈ H)
    {X : Matrix n n ℚ_[p]}
    (ht : Tendsto (fun k => slope p (a+k) (x ^ (p.val ^ k))) atTop (𝓝 X)) :
    X ∈ space p H := by
  simp_rw [Nat.add_comm a] at ht
  exact (mem_space p).mpr (limiting_shift p _ ht (fun _ => H.pow_mem hx _))

end Depth
end OAI.NumberTheory.Transcendence.MumfordTate.J
