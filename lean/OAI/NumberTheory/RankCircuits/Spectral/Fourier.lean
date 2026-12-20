module

public import OAI.NumberTheory.RankCircuits.Spectral.Kernel

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectral

open EC Finset

/-- A shift action on lanes with invariant color. -/
structure Shift (G L B : Type*) [AddCommGroup G] where
  go : G → L → L
  color : L → B
  zero : ∀ i, go 0 i = i
  add : ∀ x y i, go (x + y) i = go x (go y i)
  inv : ∀ x i, color (go x i) = color i

namespace Shift

variable {G L B K : Type*} [AddCommGroup G]
    (s : Shift G L B)

@[simp] theorem undo (x i) : s.go (-x) (s.go x i) = i := by
  rw [← s.add, neg_add_cancel, s.zero]

@[simp] theorem redo (x i) : s.go x (s.go (-x) i) = i := by
  rw [← s.add, add_neg_cancel, s.zero]

theorem eq (x i j) : i = s.go x j ↔ s.go (-x) i = j := by
  constructor
  · rintro rfl; simp
  · rintro rfl; simp

variable [Fintype G] [DecidableEq L] [Field K] (χ : Bichar G K)

/-- Matrix action by convolution. -/
def mat (u : B × G → K) : Matrix L L K := .of fun i j =>
  ∑ z, if i = s.go z j then kern χ (fun p => u (s.color i, p)) z else 0

theorem row (u : B × G → K) (i j) : s.mat χ u i j =
    ∑ z, if i = s.go z j then kern χ (fun p => u (s.color i, p)) z else 0 := rfl

theorem col (u : B × G → K) (i j) : s.mat χ u i j =
    ∑ z, if i = s.go z j then kern χ (fun p => u (s.color j, p)) z else 0 := by
  rw [row]
  refine sum_congr rfl fun z _ => ?_
  split
  · subst i; rw [s.inv]
  · rfl

theorem vec [Fintype L] (u : B × G → K) (v : L → K) (i) :
    ∑ j, s.mat χ u i j * v j =
    ∑ z, kern χ (fun p => u (s.color i, p)) z * v (s.go (-z) i) := by
  simp_rw [row, sum_mul, show ∀ z j, i = s.go z j ↔ s.go (-z) i = j from fun z j => s.eq z i j]
  rw [sum_comm]
  simp

theorem row_arch [Fintype L] (v : AbsoluteValue K ℝ)
    (hv : ∀ n : ℕ, v n = n) {u : B × G → K} {b}
    (hu : ∀ p, v (u p) ≤ b) (i) :
    ∑ j, v (s.mat χ u i j) ≤ Fintype.card G * b := by
  simp_rw [row]
  refine (sum_le_sum (fun _ _ => abs_sum_le v _ _)).trans ?_
  rw [sum_comm]
  simp_rw [s.eq _ i, apply_ite v, map_zero, sum_ite_eq, ite_eq_left (mem_univ _)]
  exact (sum_le_sum (fun z _ => kern_arch χ v hv (fun p => hu (s.color i, p)) z)).trans
    (by simp)

theorem col_arch [Fintype L] (v : AbsoluteValue K ℝ)
    (hv : ∀ n : ℕ, v n = n) {u : B × G → K} {b}
    (hu : ∀ p, v (u p) ≤ b) (j) :
    ∑ i, v (s.mat χ u i j) ≤ Fintype.card G * b := by
  simp_rw [col]
  refine (sum_le_sum (fun _ _ => abs_sum_le v _ _)).trans ?_
  rw [sum_comm]
  simp_rw [apply_ite v, map_zero, sum_ite_eq', ite_eq_left (mem_univ _)]
  exact (sum_le_sum (fun z _ => kern_arch χ v hv (fun p => hu (s.color j, p)) z)).trans
    (by simp)

theorem mat_add (u v : B × G → K) :
    s.mat χ (u + v) = s.mat χ u + s.mat χ v := by
  ext
  simp [row, kern, mul_add, sum_add_distrib, add_div]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by rw [ite_add_ite, add_zero]

variable [CharZero K] {χ} (hp : χ.Perfect)
include hp

/-- Scalar action on colors times character. -/
theorem mode (b : B → K) (z : B → G) (i j) :
    s.mat χ (fun x => b x.1 * χ x.2 (z x.1)) i j =
    if i = s.go (z (s.color i)) j then b (s.color i) else 0 := by
  classical
  have k (a : B) (x) :
      kern χ (fun p => b a * χ p (z a)) x = if x = z a then b a else 0 := by
    have r := congrArg (b a * ·) (kern_char hp (z a) x)
    simpa [kern, ← mul_div_assoc, mul_sum, mul_left_comm] using r
  simp_rw [row, k]
  rw [sum_eq_single (z (s.color i))]
  · simp
  · intros; simp [*]
  · simp

theorem color_mat (b : B → K) :
    s.mat χ (fun x => b x.1) = Matrix.diagonal (b ∘ s.color) := by
  ext i j
  simpa [Matrix.diagonal_apply, s.zero] using s.mode hp b (fun _ => 0) i j

theorem wave (z : G) (i j) :
    s.mat χ (fun x => χ x.2 z) i j = if i = s.go z j then 1 else 0 := by
  simpa using s.mode hp (fun _ => 1) (fun _ => z) i j

variable [Fintype L]

theorem mat_mul (u v : B × G → K) :
    s.mat χ (u * v) = s.mat χ u * s.mat χ v := by
  ext i j
  rw [Matrix.mul_apply, s.vec χ u (fun k => s.mat χ v k j)]
  simp_rw [row, Pi.mul_apply, kern_mul hp, s.inv]
  have hite (P : Prop) [Decidable P] (f : G → K) :
      (if P then ∑ x, f x else 0) = ∑ x, if P then f x else 0 := by
    split <;> simp [*]
  simp_rw [hite]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun z => ?_
  have go : s.go (-x) i = s.go (z - x) j ↔ i = s.go z j := by
    rw [← s.eq x, ← s.add, add_sub_cancel]
  simp [go]

/-- The Fourier spectrum. -/
def spec : Spectrum K L (B × G) where
  mat := {
    toFun := s.mat χ
    map_zero' := (s.color_mat hp (fun _ => 0)).trans Matrix.diagonal_zero
    map_add' := s.mat_add χ
    map_one' := (s.color_mat hp (fun _ => 1)).trans Matrix.diagonal_one
    map_mul' := s.mat_mul hp
    commutes' r := by
      rw [Matrix.algebraMap_eq_diagonal]
      exact s.color_mat hp (fun _ => r)
  }
  den := Fintype.card G
  den_pos := Fintype.card_pos
  arch v hv _ _ hu i := ⟨s.row_arch χ v hv hu i, s.col_arch χ v hv hu i⟩
  fin v hv u _ hu i j := by
    change v (_ * s.mat χ u i j) ≤ _
    rw [row, mul_sum]
    refine (hv.apply_sum_le_sup univ_nonempty).trans (sup'_le _ _ fun z _ => ?_)
    split
    · exact kern_fin χ v hv (fun p => hu (s.color i, p)) z
    · rw [mul_zero, map_zero]; exact (v.nonneg _).trans (hu (s.color i, z))

@[simp] theorem spec_mat (u) : (s.spec hp).mat u = s.mat χ u := rfl
@[simp] theorem spec_den : (s.spec hp).den = Fintype.card G := rfl

end Shift

end OAI.NumberTheory.RankCircuits.Spectral
