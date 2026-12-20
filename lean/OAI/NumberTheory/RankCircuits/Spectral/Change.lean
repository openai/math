module

public import OAI.NumberTheory.RankCircuits.Spectral.Fourier

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectral

open EC Finset

variable {G H K : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
    [Field K] [CharZero K] {χ : Bichar G K} {ψ : Bichar H K}

/-- When `u` factors through a smaller spectrum (`v`), its spatial kernel is
the pushforward of the smaller spatial kernel. This version allows affine
changes on spectrum: multiply the small kernel by character `c` before pushing. -/
theorem kern_affine [DecidableEq G] (hx : χ.Perfect) (hy : ψ.Perfect)
    (p : G → H) (f : H → G) (c : H → K)
    (h : ∀ x z, ψ (p x) z = c z * χ x (f z))
    {u : G → K} {v : H → K} (hu : ∀ x, u x = v (p x)) (y) :
    kern χ u y = ∑ z, if y = f z then kern ψ v z * c z else 0 := by
  have e x : u x = ∑ z, (kern ψ v z * c z) * χ x (f z) := by
    simp_rw [mul_assoc, ← h, kern_inv hy, hu]
  rw [kern]
  simp_rw [e, mul_sum]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun z _ => ?_
  simp_rw [mul_left_comm (χ y _) (kern ψ v z * c z)]
  rw [← mul_sum, hx.orthogonal]
  split
  · exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  · simp

namespace Shift

variable {L M B C : Type*} [DecidableEq L] [DecidableEq M]
    {s : Shift G L B} {t : Shift H M C}

theorem row_affine (hx : χ.Perfect) (hy : ψ.Perfect)
    (p : G → H) (f : H → G) (c : H → K)
    (h : ∀ x z, ψ (p x) z = c z * χ x (f z))
    {u : B × G → K} {v : H → K} {i : L}
    (hu : ∀ x, u (s.color i, x) = v (p x)) (j) :
    s.mat χ u i j = ∑ z, if i = s.go (f z) j then kern ψ v z * c z else 0 := by
  classical
  have hite (P : Prop) [Decidable P] (g : H → K) :
      (if P then ∑ x, g x else 0) = ∑ x, if P then g x else 0 := by
    split <;> simp [*]
  simp_rw [row, kern_affine hx hy p f c h (u := fun x => u (s.color i, x)) hu, hite]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_eq_single (f z)]
  · simp
  · intro y _ hy; simp [hy]
  · simp

/-- Entry comparison. E.g. to conjugate actions under a lane permutation
`e` set `k=e i`, `l=e j`. -/
theorem compare (hx : χ.Perfect) (hy : ψ.Perfect)
    (p : G → H) (f : H → G)
    (h : ∀ x z, ψ (p x) z = χ x (f z))
    {u : B × G → K} {v : C × H → K} {i j : L} {k l : M}
    (hu : ∀ x, u (s.color i, x) = v (t.color k, p x))
    (hs : ∀ z, i = s.go (f z) j ↔ k = t.go z l) :
    s.mat χ u i j = t.mat ψ v k l := by
  have h' : ∀ x z, ψ (p x) z = 1 * χ x (f z) := by simp [h]
  rw [row_affine hx hy p f (fun _ => 1) h' (v := fun x => v (t.color k, x)) hu, row]
  simp [hs]

end Shift

end OAI.NumberTheory.RankCircuits.Spectral
