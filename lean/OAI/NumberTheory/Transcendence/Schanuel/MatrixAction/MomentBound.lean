module

public import OAI.NumberTheory.Transcendence.Schanuel.DigitPhase.Decoding
public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.FiniteProduct
public import OAI.NumberTheory.Transcendence.Schanuel.Register.Coordinates

/-!
# Amplified comparison for the moment method

Taking an arbitrary number of tensor factors doesn't cost in the
relative error. No entropy-of-errors estimate on large ComplexDigits needed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open StateSpace Circuit CAT
open scoped unitInterval NNReal Alphabet

namespace MatrixAction

open DigitPhase

variable {A : StateSpace} {k C₀ : ℝ} (T : MatrixAction A k C₀)
  {X : Type} [Alphabet X] {Y : Type} [Alphabet Y]

variable {T} {n : ℕ} {s : Bool} {B : ℝ}

private theorem sq_transfer {r d c : ℝ} (h : √r ≤ d+c+4) :
    r ≤ d^2 + √r * (2 * (c+4)) := by
  linarith [(Real.sqrt_le_iff.mp (le_refl (√r))).2, sq_nonneg (d - √r),
    mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg r)]

theorem Gain.dist_sq {x : A X} {r c : ℝ} (h : Gain x r c) :
    r ≤ dist x (A.anchor _ 0)^2 + √r * (2 * (c+4)) :=
  sq_transfer h.dist_le

variable [StateSpace.Facts]

/-- Near equality in the gain bound pins down the state, in metric. -/
theorem Lit.agree {x : A (Line n)} (h : T.Lit s B x)
    (hn : slots (Real.log k) ≤ n) {y : A (Line n)} (hy : Lower 0 y)
    (hp : T.pay y (color s) ≤ B)
    (hd : dist y (A.anchor _ 0)^2 ≤ Real.log k + B) :
    dist x y ^ 2 ≤ 4 * B + √(Real.log k) * (8 * (B+14)) := by
  let mid : I := ⟨1/2, by constructor <;> norm_num⟩
  have hm := T.peel.color_gain hn s (Lower.chord h.caps.lower hy mid)
  have hp' := T.pay_chord x y (color s) mid
  rw [show (mid:ℝ) = 1 / 2 from rfl] at hp'
  have hm' := (hm.mono (c' := B+10) (by linarith only [hp', h.pay, hp])).dist_sq
  have hc := cn x y mid (A.anchor _ 0)
  rw [dist_comm, dist_comm _ x, dist_comm (A.anchor _ _) y,
    show (mid:ℝ) = 1 / 2 from rfl] at hc
  linarith only [hm', hc, hd, h.dist_sq]

omit [StateSpace.Facts] [Alphabet X] [Alphabet Y] in
private theorem replace_disp [AddCommGroup Y] (f : X → Y)
    (x y : A X) (z : A Y) :
    displacement f x z ^ 2 ≤
      2 * displacement f y z ^ 2 + 8 * dist x y ^ 2 := by
  have h := dist_triangle4 (run (shear f) (x ⊠ z)) (run (shear f) (y ⊠ z)) (y ⊠ z) (x ⊠ z)
  rw [dist_run, dist_pack_right, dist_pack_right, dist_comm y x] at h
  apply (sq_le_sq' (by linarith [dist_nonneg (x := run (shear f) (x ⊠ z)) (y := x ⊠ z)]) h).trans
  unfold displacement
  nlinarith only [sq_nonneg (dist (run (shear f) (y ⊠ z)) (y ⊠ z) - 2 * dist x y)]

/-- Our per-factor error bound. -/
def ampError (B k : ℝ) : ℝ :=
  36*B + 40 + √(Real.log k) * (72*B + 936 + 4*carryPrice 6)

/-- The excess cost of displacement is at most a small error per dimension,
provided an input attaining vector which passes on each row. -/
theorem Lit.amp {x : A (Line n)} (h : T.Lit s B x)
    (hn : slots (Real.log k) ≤ n) {y : A (Line n)} (hy : Lower 0 y)
    (hp : T.pay y (color s) ≤ B)
    (hd : dist y (A.anchor _ 0)^2 ≤ Real.log k + B)
    {J : Type} [Fintype J] (f : ComplexDigits n J → ComplexDigits n J)
    (hr : ∀ j, T.pay (packPi (fun _ : J => y)) (fun a => color s (f a j)) ≤ B) :
    displacement f (packPi (fun _ : J => x)) (packPi (fun _ : J => x)) ^ 2 ≤
      Fintype.card J * ampError B k := by
  let u := packPi (fun _ : J => x)
  let v := packPi (fun _ : J => y)
  have hu : Upper 1 u := Upper.packPi fun _ => h.caps.upper
  have hv : Lower 0 v := Lower.packPi fun _ => hy
  have huv : dist u v ^ 2 ≤
      Fintype.card J * (4 * B + √(Real.log k) * (8 * (B+14))) := by
    rw [sq_packPi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    gcongr
    exact h.agree hn hy hp hd
  let b := B + 10 + √(Real.log k) * (B + (B + carryPrice 6 + 10))
  have he : defect f v u ≤ Fintype.card J * b := by
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine (defect_col_pi _ _ (fun _ : J => x)).trans (Finset.sum_le_sum fun j _ =>
      (h.defect_le hn _ hv).trans ?_)
    unfold b
    gcongr
    exact hr j
  have hm := displacement_sq_le f hv hu zero_le_one
  have hs : (Fintype.card J : ℝ) * ampError B k =
      4 * (Fintype.card J * b) +
      8 * (Fintype.card J * (4 * B + √(Real.log k) * (8 * (B+14)))) := by
    unfold b ampError
    ring
  rw [hs]
  exact (replace_disp f u v u).trans
    (add_le_add (by linarith only [hm,he]) (by gcongr))

end MatrixAction

end OAI.NumberTheory.Transcendence.Schanuel
