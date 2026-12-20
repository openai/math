module

public import OAI.NumberTheory.RankCircuits.Trop.Defs

/-! Elementary properties of coarse comparison. -/

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Growth

variable {K : Type*} [Field K] [LinearOrder K]

/-- Size assigned to scale parameter `g`. -/
def scale (g : K) := max 2 |g|

variable [IsStrictOrderedRing K] {x y z w g g' : K}

omit [IsStrictOrderedRing K] in
theorem two_le_scale (g : K) : 2 ≤ scale g := le_max_left _ _
theorem scale_pos (g : K) : 0 < scale g := lt_of_lt_of_le zero_lt_two (two_le_scale g)

namespace Grow

omit [IsStrictOrderedRing K] in
theorem of_abs_le (h : |x| ≤ |y|) : x ≼ₐ[g] y := ⟨0, by simpa using h⟩

omit [IsStrictOrderedRing K] in
theorem refl (x : K) : x ≼ₐ[g] x := of_abs_le le_rfl

omit [IsStrictOrderedRing K] in
theorem rfl : x ≼ₐ[g] x := refl x

theorem trans (h : x ≼ₐ[g] y) (h' : y ≼ₐ[g] z) : x ≼ₐ[g] z := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨n, hn⟩ := h'
  refine ⟨m+n, hm.trans ?_⟩
  rw [pow_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left hn (pow_nonneg (scale_pos g).le _)

theorem zero (y : K) : 0 ≼ₐ[g] y := of_abs_le <| by simp

theorem eq_zero (h : x ≼ₐ[g] 0) : x = 0 := by
  obtain ⟨_, h⟩ := h; simpa using h

theorem nonzero (h : x ≼ₐ[g] y) (hx : x ≠ 0) : y ≠ 0 := by
  intro e; subst y; exact hx h.eq_zero

theorem mul (h : x ≼ₐ[g] y) (h' : z ≼ₐ[g] w) : x*z ≼ₐ[g] y*w := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨n, hn⟩ := h'
  refine ⟨m+n, ?_⟩
  rw [abs_mul, abs_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul hm hn (abs_nonneg z) ((abs_nonneg x).trans hm)

theorem pow (h : x ≼ₐ[g] y) (n : ℕ) : x^n ≼ₐ[g] y^n := by
  induction n with
  | zero => simpa using (refl (g := g) 1)
  | succ n ih => simpa only [pow_succ] using ih.mul h

/-- The scale is moderate relative to itself. -/
theorem scale_self (g : K) : scale g ≼ₐ[g] 1 :=
  ⟨1, by rw [abs_of_pos (scale_pos g), pow_one, abs_one, mul_one]; exact le_refl _⟩

theorem mono_scale (h : x ≼ₐ[g] y) (hs : scale g ≼ₐ[g'] 1) : x ≼ₐ[g'] y := by
  obtain ⟨n, hn⟩ := h
  have : |x| ≤ |scale g ^ n * y| := by
    rwa [abs_mul, abs_of_pos (pow_pos (scale_pos g) n)]
  exact (of_abs_le this).trans (by simpa using (hs.pow n).mul (refl y))

theorem weaken (h : x ≼ y) : x ≼ₐ[g] y :=
  h.mono_scale (by
    have : |scale 2| ≤ |scale g| := by
      rw [abs_of_pos (scale_pos _), abs_of_pos (scale_pos _)]
      simp [scale]
    exact (of_abs_le this).trans (scale_self g))

theorem add_of_abs_le (h : |x| ≤ |y|) : x+y ≼ₐ[g] y := by
  refine ⟨1, ?_⟩; rw [pow_one]
  apply (abs_add_le x y).trans
  apply (add_le_add_left h _).trans
  rw [← two_mul]
  exact mul_le_mul_of_nonneg_right (two_le_scale g) (abs_nonneg y)

theorem add (h : x ≼ₐ[g] z) (h' : y ≼ₐ[g] z) : x+y ≼ₐ[g] z := by
  rcases le_total |x| |y| with e | e
  · exact (add_of_abs_le e).trans h'
  · rw [add_comm]; exact (add_of_abs_le e).trans h

theorem nsmul (x : K) (n : ℕ) : n • x ≼ₐ[g] x := by
  induction n with
  | zero => simpa using (zero (g := g) x)
  | succ n ih => simpa only [succ_nsmul] using ih.add rfl

end Grow

omit [IsStrictOrderedRing K] in
theorem Much.abs_lt (h : x ≺ₐ[g] y) : |x| < |y| := lt_of_not_ge fun e => h (.of_abs_le e)

omit [IsStrictOrderedRing K] in
theorem Much.grow (h : x ≺ₐ[g] y) : x ≼ₐ[g] y := .of_abs_le h.abs_lt.le

theorem Much.nonzero (h : x ≺ₐ[g] y) : y ≠ 0 := fun e => h (e ▸ Grow.zero x)

theorem Grow.trans_much (h : x ≼ₐ[g] y) (h' : y ≺ₐ[g] z) : x ≺ₐ[g] z :=
  fun e => h' (e.trans h)

theorem Much.trans_grow (h : x ≺ₐ[g] y) (h' : y ≼ₐ[g] z) : x ≺ₐ[g] z :=
  fun e => h (h'.trans e)

theorem Much.trans (h : x ≺ₐ[g] y) (h' : y ≺ₐ[g] z) : x ≺ₐ[g] z := h.trans_grow h'.grow

theorem Much.add (h : x ≺ₐ[g] z) (h' : y ≺ₐ[g] z) : x+y ≺ₐ[g] z := by
  rcases le_total |x| |y| with e | e
  · exact (Grow.add_of_abs_le e).trans_much h'
  · rw [add_comm]; exact (Grow.add_of_abs_le e).trans_much h

end OAI.NumberTheory.RankCircuits.Growth
