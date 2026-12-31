module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Corner

/-!
# Newton CH and corner compression

We use the trace algorithm for computing characteristic coefficients
(Faddeev–LeVerrier). Consider the putative CH constraint even for
weighted traces, not known integral. In a trace-one corner it
leaves only nilpotents and scalars.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

variable {A : Type*} [Ring A] [Algebra ℂ A]
variable (t : A →ₗ[ℂ] ℂ)

def level (x : A) : ℕ → A
  | 0 => 1
  | m + 1 =>
      let a := x * level x m
      a - (((m : ℂ) + 1)⁻¹ * t a) • 1

lemma level_commute (x : A) (m : ℕ) : Commute x (level t x m) := by
  induction m with
  | zero => exact Commute.one_right _
  | succ m ih =>
    exact ((Commute.refl x).mul_right ih).sub_right ((Commute.one_right x).smul_right _)

namespace IsTrace

variable {t} (h : IsTrace t) {p : A} (pp : p * p = p) (tp : t p = 1)

include h pp tp

/-- An eventual idempotent can't carry more trace than is available. -/
private lemma collapse {c : A} (l : p * c = c) (r : c * p = c)
    (large : 1 ≤ (t c).re)
    {m : ℕ} (rel : c ^ (m + 1) * c = c ^ (m + 1)) : c = p := by
  let d := c ^ (m + 1)
  have ld : p * d = d := by unfold d; rw [pow_succ', ← mul_assoc, l]
  have rd : d * p = d := by unfold d; rw [pow_succ, mul_assoc, r]
  have dc : d * c = d := rel
  have cd : c * d = d := (pow_succ' ..).symm.trans ((pow_succ ..).trans rel)
  have cnd (k) : c ^ k * d = d := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_assoc, cd, ih]
  have dd : d * d = d := cnd _
  have nil (k) : (c - d) ^ (k + 1) = c ^ (k + 1) - d := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, sub_mul, mul_sub, mul_sub, cnd, dc, dd, sub_self, sub_zero, ← pow_succ]
  have e := h.nil (x := c - d) ⟨m + 1, by rw [nil]; exact sub_self _⟩

  have : t c = t d := sub_eq_zero.mp ((map_sub ..).symm.trans e)
  have eqd : p = d := by
    apply sub_eq_zero.mp
    by_contra ne
    have := h.pos (by rw [sub_mul, mul_sub, mul_sub, pp, ld, rd, dd, sub_self, sub_zero]) ne
    rw [map_sub, tp, ← ‹t c = t d›, Complex.sub_re, Complex.one_re] at this
    exact large.not_gt (sub_pos.mp this)
  rwa [← eqd, r] at cd

/-- In a trace-one corner, a CH element is nilpotent or scalar.
We even allow extra powers of x so we can peel to the last nonzero coefficient. -/
theorem peel {x : A} (l : p * x = x) (r : x * p = x)
    {k n : ℕ} (e : x ^ (k + 1) * level t x n = 0) :
    IsNilpotent x ∨ x = t x • p := by
  induction n generalizing k with
  | zero =>
    left
    exact ⟨k + 1, by simpa [level] using e⟩
  | succ m ih =>
    let b := level t x m
    let w := ((m : ℂ) + 1)⁻¹ * t (x * b)
    change _ * (x * b - w • 1) = 0 at e
    rw [mul_sub, sub_eq_zero, mul_smul_comm, mul_one] at e
    by_cases hz : w = 0
    · rw [hz, zero_smul, ← mul_assoc, ← pow_succ] at e
      exact ih e
    -- Now the constant coefficient is nonzero.
    let c := w⁻¹ • (x * b)
    have xb : Commute x b := level_commute t x m
    have xc : x ^ (k + 1) * c = x ^ (k + 1) := by
      unfold c
      rw [mul_smul_comm, e, inv_smul_smul₀ hz]
    have cc : c ^ (k + 1) * c = c ^ (k + 1) := by
      have form : c ^ (k + 1) = (w⁻¹) ^ (k + 1) • (b ^ (k + 1) * x ^ (k + 1)) := by
        unfold c
        rw [smul_pow, xb.eq, xb.symm.mul_pow]
      rw [form, smul_mul_assoc, mul_assoc, xc]

    have tc : t c = m + 1 := by
      have hm : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      unfold c
      rw [map_smul, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ hz,
        mul_comm w]
      unfold w
      rw [mul_inv_cancel_left₀ hm]
    have eq : c = p := h.collapse pp tp
      (by unfold c; rw [mul_smul_comm, ← mul_assoc, l])
      (by unfold c; rw [smul_mul_assoc, xb.eq, mul_assoc, r])
      (by rw [tc]; simp)
      cc
    rw [eq, tp] at tc
    have : m = 0 := by
      rw [eq_comm, add_eq_right] at tc
      exact_mod_cast tc
    subst m
    -- Thus the last nonzero coefficient has degree one.
    right
    have bv : b = 1 := rfl
    have wv : w = t x := by simp [w, bv]
    rw [← eq, ← wv]
    unfold c
    rw [smul_inv_smul₀ hz, bv, mul_one]

end IsTrace
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
