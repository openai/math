/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module

public import OAI.NumberTheory.RankCircuits.Ramp.Digits

/-!
Squared digit movement along the ramp. For a shift u we
track exact coefficient cost (stroke) and the cost tightened by
storage at the hot end (draw), needed for the masking comparison.
In the bulk, movement per digit is u/gain to mesh.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous

variable (E : EC.Env)

@[internal] def stroke (p q : ℝˢ) (n : ℕˢ) : ℝˢ :=
  digits E n (fun j => (theta E p j - theta E q j)^2)

@[internal] def lever (p q : ℝˢ) (j : ℕˢ) : ℝˢ :=
  min (due E p j) (due E q j - due E p j)

@[internal] def draw (p q : ℝˢ) (n : ℕˢ) : ℝˢ :=
  digits E n (fun j => lever E p q j ^ 2)

theorem lever_bounds {p q : ℝˢ} (h : q ≤ p) (j : ℕˢ) :
    0 ≤ lever E p q j ∧ lever E p q j ≤ due E p j ∧
      due E p j + lever E p q j ≤ due E q j := by
  unfold lever
  trop [due_mono E h j]

theorem draw_le {p q : ℝˢ} (h : q ≤ p) (n : ℕˢ) :
    draw E p q n ≤ stroke E p q n := by
  have pt (j : ℕˢ) : lever E p q j ^ 2 ≤ (theta E p j - theta E q j)^2 := by
    gcongr ?_^2 <;> trop [lever_bounds E h j]
  have bp := (bitMass_pos E).le
  standardize with pt bp
  exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (pt j) bp)

variable {p q : ℝˢ} {n : ℕˢ}

/-- Digit temperature increase, per shift. -/
theorem theta_upper (ord : q ≤ p) (j : ℕˢ) :
    theta E p j - theta E q j ≤ (p-q+mesh)/gain := by
  unfold theta
  exact (temp_upper (by cash)).trans_eq (by ring)

/-- Enough in the bulk. -/
theorem lever_lower (ord : q ≤ p) {j : ℕˢ}
    (a : p - W + (p-q) ≤ bitDepth E j)
    (b : bitDepth E j ≤ q - cutoff) :
    (p-q-mesh)/gain ≤ lever E p q j := by
  unfold lever due theta
  refine le_min ?_ ?_
  · have lower := temp_lower (x:=p - bitDepth E j) (by cash) le_rfl
    cash [temp_bounds W, gain_pos]
  · have lower := temp_lower (x:=q-bitDepth E j) (y:=p-bitDepth E j)
      (by cash) (by cash)
    cash [gain_pos]

private theorem widen {u b : ℝˢ} (p : 0 ≤ u) (w : u ≤ 4*T)
    (wide : b ≤ W + U^953) :
    b * ((u+mesh)/gain)^2 ≤ u^2 + u^2 / U^65 + 1 := by
  have g : 0 < W := by trop
  rw [div_pow,gain_sq]
  have tiny : (u+mesh)^2 ≤ u^2 + 1/4 := by
    rw [add_sq]; trop
  have slack : W + U^953 ≤ W * (1 + (U^65)⁻¹) := by
    rw [mul_add,mul_one]; trop
  rw [show b * ((u+mesh)^2 / W) = (b/W) * (u+mesh)^2 by ring]
  have bb : b/W ≤ 1+(U^65)⁻¹ := by cash
  refine (mul_le_mul bb tiny (by cash) ?_).trans ?_
  · trop
  cash [show 0 < U by trop, show (U^65)⁻¹ ≤ 1 by trop]

private theorem narrow {u b : ℝˢ} (p : 0 ≤ u) (w : u ≤ 4*T)
    (wide : W - U^953 ≤ b) :
    u^2 - u^2 / U^65 - 1 ≤ b * (max (u-mesh) 0/gain)^2 := by
  have g : 0 < W := by trop
  rw [div_pow,gain_sq,show b * (max (u-mesh) 0^2 / W) =
    (b/W) * max (u-mesh) 0^2 by ring]
  have tiny : u^2 - 1 ≤ max (u-mesh) 0^2 := by
    rcases le_total 0 (u-mesh) with h|h
    · rw [max_eq_left h,sub_sq]; trop
    · rw [max_eq_right h]; trop
  have slack : W * (1 - (U^65)⁻¹) ≤ W - U^953 := by rw [mul_sub,mul_one]; trop
  have bb : 1-(U^65)⁻¹ ≤ b/W := by cash
  calc
    _ ≤ (1-(U^65)⁻¹) * (u^2 - 1) := by cash [show 0 < U by trop]
    _ ≤ (1-(U^65)⁻¹) * max (u-mesh) 0^2 := mul_le_mul_of_nonneg_left tiny (by trop)
    _ ≤ _ := mul_le_mul_of_nonneg_right bb (by cash)

theorem stroke_upper (lo : 3*W ≤ p) (hi : p ≤ n * bitMass E)
    (ord : q ≤ p) (w : p-q ≤ 4*T) :
    stroke E p q n ≤ (p-q)^2 + (p-q)^2 / U^65 + 1 := by
  refine le_trans (digits_upper E (f := fun j => (theta E p j - theta E q j)^2)
    (a := q - (W + cutoff)) (u := ((p-q+mesh)/gain)^2)
    (by intro; standardize; rfl) (by trop) (by trop) hi (by cash) ?_ ?_) (widen (by cash) w (by trop))
  · intro j _ _
    exact pow_le_pow_left₀ (sub_nonneg.mpr (theta_mono E ord j)) (theta_upper E ord j) _
  · intro j _
    rintro (h|h)
    · rw [theta_bright E h,theta_bright E (by cash)]; cash
    · rw [theta_dark E h,theta_dark E (by cash)]; cash

theorem draw_lower (lo : 3*W ≤ p) (hi : p ≤ n * bitMass E)
    (ord : q ≤ p) (w : p-q ≤ 4*T) :
    (p-q)^2 - (p-q)^2 / U^65 - 1 ≤ draw E p q n := by
  refine le_trans (?_) (digits_lower E (f := fun j => lever E p q j ^ 2)
    (a := p - W + (p-q)) (b := q - cutoff) (u := (max (p-q-mesh) 0/gain)^2)
    (by intro; standardize; rfl) (by trop) (by trop) (by trop) (by cash) ?_ (by intro; cash))
  · exact narrow (by cash) w (by trop)
  · intro j a b
    refine pow_le_pow_left₀ (by trop) ?_ _
    cash [lever_lower E ord a.le b,lever_bounds E ord j,gain_pos]

end OAI.NumberTheory.RankCircuits.Ramp
