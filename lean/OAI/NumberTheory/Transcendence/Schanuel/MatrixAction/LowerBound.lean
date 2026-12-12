module

public import OAI.NumberTheory.Transcendence.Schanuel.DigitPhase.Extremal
public import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.DyadicShift
public import OAI.NumberTheory.Transcendence.Schanuel.DigitPhase.Width

/-!
# Lower bound in the phase query test

We restrict along an axis and then to a leading digit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open StateSpace Circuit CAT
open scoped unitInterval Alphabet

namespace MatrixAction

open DigitPhase

variable {A : StateSpace} {k C₀ : ℝ} (T : MatrixAction A k C₀)
  {X : Type} [Alphabet X] {Y : Type} [Alphabet Y]
  {Q K : Type} [Alphabet Q] [Alphabet K]

/-- Peel: phase price doesn't increase when passing to a quotient or kernel
grading (with matched drift term in the latter case). -/
structure Peel : Prop where
  q {X Q K : Type} [Alphabet X] [Alphabet Q] [Alphabet K]
      (e : X ≃ Q × K) (x : A X) (z : Q → ℂ) :
    T.pay (gradeQuotient e x) z ≤ T.pay x (fun a => z (e a).1)
  k {X Q K : Type} [Alphabet X] [Alphabet Q] [Alphabet K]
      (e : X ≃ Q × K) {x : A X} (hx : Lower 0 x)
      (z : K → ℂ) (w : Q → ℂ) {c : ℝ} (hw : ∀ b, ‖w b‖ ≤ c) :
    T.pay (gradeKernel e x) z ≤ T.pay x (fun a => z (e a).2 + w (e a).1) + 2*c

variable {T}

theorem Peel.k_only (p : T.Peel) (e : X ≃ Q × K) {x : A X} (hx : Lower 0 x)
    (z : K → ℂ) :
    T.pay (gradeKernel e x) z ≤ T.pay x (fun a => z (e a).2) := by
  simpa using p.k e hx z (fun _ => 0) (c := 0) (by simp)

variable [StateSpace.Facts]

/-- Lower-bound witness on a less wide register. -/
structure Slice (T : MatrixAction A k C₀) (x : A X) (z : X → ℂ) (y : A Y) (w : Y → ℂ)
    (c : ℝ) : Prop where
  lower : Lower 0 y
  pay_le : T.pay y w ≤ T.pay x z + c
  length_le : A.length y ≤ A.length x
  dist_le : dist y (A.anchor _ 0) ≤ dist x (A.anchor _ 0)

theorem Peel.slice (p : T.Peel) (e : X ≃ Q × K) {x : A X} (hx : Lower 0 x)
    (z : X → ℂ) (v : K → ℂ) (w : Q → ℂ) {c : ℝ} (hw : ∀ b, ‖w b‖ ≤ c)
    (hz : ∀ a b, z (e.symm (a,b)) = v b + w a) :
    T.Slice x z (gradeKernel e x) v (2*c) := by
  refine ⟨hx.gradeKernel _, ?_, ?_, ?_⟩
  · rw [show z = fun a => v (e a).2 + w (e a).1 from funext fun a => by simpa using hz (e a).1 (e a).2]
    exact p.k e hx v w hw
  · rw [← grade_length e x]
    exact le_add_of_nonneg_left (by simpa using Lower.le_length (hx.gradeQuotient e))
  · simpa only [gradeKernel_anchor] using dist_gradeKernel e x (A.anchor _ 0)

variable {n m : ℕ}

/-- Read out a leading digit by grading. Also used in small-shear testing. -/
theorem Peel.slice_digit (p : T.Peel) (hm : m ≤ n)
    {x : A (Bits n)} (hx : Lower 0 x) {t : ℂ} (ht : ‖t‖ ≤ 1) :
    ∃ y : A (Bits m), T.Slice x (fun a => t * a.frac) y (fun a => t * a.frac) 2 := by
  rw [show (2:ℝ) = 2*1 by simp]
  refine ⟨_, p.slice (Bits.chart (n-m) m (Nat.sub_add_cancel hm).symm)
    hx _ _ (fun b => t * ((b.frac:ℂ) / 2^m)) ?_ ?_⟩
  · intro b
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg b.frac_nonneg, norm_pow,
      Complex.norm_ofNat]
    exact (mul_le_of_le_one_left (div_nonneg b.frac_nonneg (by positivity)) ht).trans
      ((div_le_one (by positivity)).mpr (b.frac_lt_one.le.trans (one_le_pow₀ (by norm_num))))
  · intro a b
    rw [Bits.chart_symm_frac]
    push_cast; ring

theorem Peel.slice_axis (p : T.Peel) {x : A (Line n)} (hx : Lower 0 x)
    {t τ : ℂ} (ht : ‖t‖ ≤ 1) (hτ : ‖τ‖ ≤ 4) :
    ∃ y : A (Bits n),
      T.Slice x (fun a => t * (a.1.frac + τ * a.2.frac)) y (fun a => t * a.frac) 8 := by
  rw [show (8:ℝ) = 2*4 by norm_num]
  refine ⟨_, p.slice (Equiv.prodComm ..) hx _ _ (fun b => t * τ * b.frac) ?_ ?_⟩
  · intro b
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg b.frac_nonneg]
    calc
      ‖t‖ * ‖τ‖ * b.frac ≤ 1 * 4 * 1 := by
        have := b.frac_nonneg; have := b.frac_lt_one.le; gcongr
      _ = 4 := by norm_num
  · intro a b; simp [mul_add, mul_assoc]

/-- Read the lower bound on a digit. -/
structure Gain (x : A X) (r c : ℝ) : Prop where
  length : r ≤ A.length x + 10 + √r * c
  dist_le : √r ≤ dist x (A.anchor _ 0) + c + 4

omit [StateSpace.Facts] in
theorem Gain.mono {x : A X} {r c c' : ℝ} (g : Gain x r c) (h : c ≤ c') :
    Gain x r c' :=
  ⟨g.length.trans (by gcongr), g.dist_le.trans (by gcongr)⟩

omit [StateSpace.Facts] in
theorem Slice.pull {x : A X} {z : X → ℂ} {y : A Y} {w : Y → ℂ} {r c b : ℝ}
    (s : T.Slice x z y w c) (g : Gain y r (T.pay y w + b)) :
    Gain x r (T.pay x z + (c+b)) := by
  have h : Gain x r (T.pay y w + b) :=
    ⟨g.length.trans (by gcongr; exact s.length_le),
      g.dist_le.trans (by gcongr; exact s.dist_le)⟩
  exact h.mono (by rw [← add_assoc]; gcongr; exact s.pay_le)

omit [StateSpace.Facts] in
theorem gain_of_digit (x : A X) {r c : ℝ}
    (hr : width X ≤ r) (he : r ≤ width X + 10) (hc : 0 ≤ c)
    (hl : width X ≤ A.length x + √(width X) * c) :
    Gain x r c := by
  constructor
  · calc
      r ≤ _ := he
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hr) hc]
  · have hw := width_nonneg X
    have hl' : A.length x ≤ √(width X) * dist x (A.anchor X 0) := by
      have h := (A.lipschitz_length X).dist_le_mul x (A.anchor X 0)
      rw [Real.dist_eq, length_anchor, zero_mul, sub_zero] at h
      exact (le_abs_self _).trans h
    have hx : √(width X) ≤ dist x (A.anchor X 0) + c := by
      rcases hw.eq_or_lt with h|h
      · rw [← h, Real.sqrt_zero]; positivity
      · apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr h)
        rw [mul_add, Real.mul_self_sqrt hw]
        exact hl.trans (by gcongr)
    refine (Real.sqrt_le_iff.mpr ⟨show 0 ≤ √(width X)+4 by positivity, ?_⟩).trans (by gcongr)
    nlinarith [Real.sq_sqrt hw, Real.sqrt_nonneg (width X)]

theorem Peel.bits_gain (p : T.Peel) (hn : slots (Real.log k) ≤ n)
    {x : A (Bits n)} (hx : Lower 0 x) :
    Gain x (Real.log k) (T.pay x (fun a => (a.frac : ℂ)) + 2) := by
  by_cases hk : 8 ≤ k
  · let m := slots (Real.log (k/8))
    have hr : 0 ≤ Real.log (k/8) := Real.log_nonneg (by linarith)
    have hr' : Real.log (k/8) ≤ Real.log k :=
      Real.log_le_log (by linarith) (by linarith)
    obtain ⟨y,s⟩ := p.slice_digit ((slots_mono hr').trans hn) hx
      (show ‖(1:ℂ)‖ ≤ 1 by simp)
    simp only [one_mul] at s
    rw [← add_zero (2:ℝ)]
    apply s.pull
    rw [add_zero]
    apply gain_of_digit _ ((width_slots_le hr).trans hr') _ (T.pay_nonneg ..)
    · exact T.direct_length (by
        have h := mesh_le hr
        rw [Real.exp_log (by linarith)] at h
        linarith) s.lower
    · have h := slots_residue (Real.log (k/8))
      linarith [Real.log_div (show k ≠ 0 by linarith) (show (8:ℝ) ≠ 0 by norm_num),
        Real.log_le_sub_one_of_pos (show (0:ℝ) < 8 by norm_num)]
  · have hl : 0 ≤ A.length x := by simpa using Lower.le_length hx
    have hr := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le T.one_le_k)
    apply Gain.mono (c := 0)
    · constructor
      · linarith
      · rw [Real.sqrt_le_iff]; constructor
        · positivity
        · nlinarith [dist_nonneg (x := x) (y := A.anchor _ 0)]
    · exact add_nonneg (T.pay_nonneg ..) (by norm_num)

theorem Peel.line_gain (p : T.Peel) (hn : slots (Real.log k) ≤ n)
    {τ : ℂ} (hτ : ‖τ‖ ≤ 4)
    {x : A (Line n)} (hx : Lower 0 x) :
    Gain x (Real.log k) (T.pay x (fun a => a.1.frac + τ * a.2.frac) + 10) := by
  obtain ⟨y,s⟩ := p.slice_axis hx (show ‖(1:ℂ)‖ ≤ 1 by simp) hτ
  simp only [one_mul] at s
  rw [show (10:ℝ)=8+2 by norm_num]
  exact s.pull (p.bits_gain hn s.lower)

theorem Peel.color_gain (p : T.Peel) (hn : slots (Real.log k) ≤ n)
    (s : Bool) {x : A (Line n)} (hx : Lower 0 x) :
    Gain x (Real.log k) (T.pay x (color s) + 10) := by
  rw [funext (color_eq s)]
  exact p.line_gain hn (by rw [norm_twist, Complex.norm_I]; norm_num) hx

omit [StateSpace.Facts] in
theorem tone_chart (lo hi : ℕ) (h : n = lo + hi) (τ : ℂ) (a : Line n) :
    tone lo τ a = ((Line.chart lo hi h a).1.1.frac : ℂ) + τ * (Line.chart lo hi h a).1.2.frac := by
  have e : Line.cut 0 lo a = (Line.chart lo hi h a).1 := by
    unfold Line.cut
    rw [Bits.cut_zero_eq_low (by omega), Bits.cut_zero_eq_low (by omega)]
    rfl
  rw [tone, e]

theorem Peel.one (p : T.Peel) (lo hi : ℕ) {n} (h : n = lo + hi)
    (hk : k ≤ 2^lo) {τ : ℂ} (hτ : ‖τ‖ ≤ 4)
    {x : A (Line n)} (hx : Lower 0 x) :
    √(Real.log k) ≤ dist x (step A lo hi h) + 64 * (1 + T.pay x (tone lo τ)) := by
  let e := Line.chart lo hi h
  let v (a : Line lo) : ℂ := a.1.frac + τ * a.2.frac
  have hp : T.pay (gradeQuotient e x) v ≤ T.pay x (tone lo τ) := by
    rw [funext (tone_chart lo hi h τ)]
    exact p.q ..
  have hd := dist_gradeQuotient e x (step A lo hi h)
  rw [show gradeQuotient e (step A lo hi h) = A.anchor _ 0 from gradeQuotient_pack ..] at hd
  have hk' := slots_le (zero_lt_one.trans_le T.one_le_k) hk
  have hg : Gain (gradeQuotient e x) (Real.log k) (T.pay (gradeQuotient e x) v + 10) :=
    p.line_gain hk' hτ (hx.gradeQuotient e)
  linarith [hg.dist_le, T.pay_nonneg x (tone lo τ)]

omit [StateSpace.Facts] in
private theorem pair_scalar {r d a b e f : ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (ha : √r ≤ a + 64 * (1 + e))
    (hb : √r ≤ b + 64 * (1 + f)) (h : a^2+b^2 ≤ d^2) :
    √(2*r) ≤ d + 128 * (1+e+f) := by
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  have hs : (1:ℝ) ≤ √2 := by norm_num
  have hd' : a+b ≤ √2 * d := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    nlinarith [sq_nonneg (a-b)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < √2 by positivity)
  rw [← mul_assoc, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  linarith [le_mul_of_one_le_left (show 0 ≤ 128*(1+e+f) by positivity) hs]

theorem Peel.two (p : T.Peel) (lo hi : ℕ) {n} (h : n = lo + hi)
    (hk : k ≤ 2^lo) {τ τ' : ℂ} (hτ : ‖τ‖ ≤ 4) (hτ' : ‖τ'‖ ≤ 4)
    {x : A (Line n × Line n)} (hx : Lower 0 x) :
    √(2 * Real.log k) ≤ dist x (step A lo hi h ⊠ step A lo hi h) +
      128 * (1 + T.pay x (fun y => tone lo τ y.1) + T.pay x (fun y => tone lo τ' y.2)) := by
  let e := Equiv.refl (Line n × Line n)
  have h₁ := p.one lo hi h hk hτ (hx.gradeQuotient e)
  have h₂ := p.one lo hi h hk hτ' (hx.gradeKernel e)
  have hd := dist_grade e x (run e.symm (step A lo hi h ⊠ step A lo hi h))
  rw [gradeQuotient_pack, gradeKernel_pack,
    show ∀ y : A (Line n × Line n), run e.symm y = y from fun y => run_id y] at hd
  refine pair_scalar dist_nonneg (T.pay_nonneg ..) (T.pay_nonneg ..)
    (h₁.trans ?_) (h₂.trans ?_) hd
  · gcongr; exact p.q ..
  · gcongr; exact p.k_only e hx _

end MatrixAction
end OAI.NumberTheory.Transcendence.Schanuel
