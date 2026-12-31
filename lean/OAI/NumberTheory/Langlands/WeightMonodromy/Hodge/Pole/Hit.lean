module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Chip
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Price

/-!
# Defect accuracy

For the moving tests, the denominator-times-ideal-action contribution
can be compared without loss by multiplicativity. Here we bound the
remaining defect at each side, or extract a short factor.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole

open ArithmeticGeometry.Langlands

open FF Sen.CC Filter

variable {p : ℕ} [Fact p.Prime]

variable {s : Stage} {J u k d N : ℕ} {ε : ℝ} {c : Column} {win : Prop}

lemma center_unit (D : Scene p s J) (hJ : 2 ≤ J) (c : Column) :
    ∃ a : ℚ_[p], ‖a‖ = 1 ∧ -param D.trial.gc ^ c.n = p ^ c.depth s J * a := by
  have hdep : Depth p (-param D.trial.gc ^ c.n) (c.depth s J) := by
    rw [Column.depth, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show 1 ≤ J by omega),
      Nat.cast_one, mul_assoc]
    exact (D.shallow.pow _).neg
  have hp : Depth p ((p : ℚ_[p]) ^ c.depth s J) (c.depth s J) := by
    rw [Depth, pRad_nat, norm_pow, Padic.norm_p]
  have ha := hdep.div hp
  rw [sub_self, depth_zero_iff] at ha
  exact ⟨_,ha,(mul_div_cancel₀ _ hp.ne_zero).symm⟩

variable [Theory] {X : Type} {P : Template p X}

/-- Defect target for a column. -/
def error (P : Template p X) (s : Stage) (ε : ℝ) (u k : ℕ) (c : Column)
    (g : Gp p) (i j : X) : Plus p :=
  (p : Plus p)^(u + c.fee s + k + fee ε s) * ((-param g ^ c.n) • P.defect c.r i j)

variable [WittData]

lemma rep_error_zero {r : ℝ} {a : Side} {g : Gp p} {i j : X}
    (hf : Packed (P.w.up c.r) (P.defect c.r i j) s (fee ε s) a)
    (hr : Deep p (param g) r)
    (h : P.Ω ≠ 0 →
        s.b ≤ (u : ℝ) + c.fee s - (P.w.up c.r).slope * span s a + c.n*r) :
    Rep s a 0 (error P s ε u k c g i j) := by
  by_cases hz : P.Ω = 0
  · simp only [error, Template.defect, hz, smul_zero, Matrix.zero_apply, mul_zero]
    exact Rep.zero
  have hx : G (σ p s a) (algebraMap ℚ_[p] (Plus p) (-param g ^ c.n)) (c.n*r) := by
    rw [G, B.gauss_algebraMap]
    exact (hr.pow _).neg
  rw [error, Algebra.smul_def, mul_left_comm, pow_add, mul_assoc]
  refine Rep.of_tiny ((hx.mul (hf.bound.shift _)).mono ?_)
  push_cast
  linarith only [h hz, Nat.cast_nonneg (α := ℝ) k]

lemma rep_error_terminal (D : Scene p s J) (h : FitsX s P J d u c win N)
    {i j : X} (hf : Packed (P.w.up c.r) (P.defect c.r i j) s (fee ε s) .terminal)
    (t : D.trial.U) :
    Rep s .terminal 0 (error P s ε u k c (D.trial.gt t) i j) := by
  apply rep_error_zero hf (D.deep t)
  rw [← mul_assoc]
  exact h.terminal

lemma rep_error_center [Theta] [TLaws] (D : Scene p s J) (hJ : 2 ≤ J)
    (h : FitsX s P J d u c win N)
    {i j : X} (hf : Packed (P.w.up c.r) (P.defect c.r i j) s (fee ε s) .center)
    (hc : CenterChip s ε (P.defect c.r i j)) (hk : k ≤ fee ε s) :
    ∃ z, Rep s .center ((p : AinfC p) ^ (s.b-d) * z) (error P s ε u k c D.trial.gc i j) ∧
      (¬win → z = 0) ∧ (win → P.Ω i j ≠ 0 → short s ε z) := by
  by_cases hw : win
  · obtain ⟨a,ha,he⟩ := center_unit D hJ c
    obtain ⟨z,hz,hs⟩ := hc k a ha
    refine ⟨z, ?_, fun h' => (h' hw).elim,
      fun _ hn => hs hk (mul_ne_zero (pow_ne_zero _ t_ne_zero) hn)⟩
    rw [error, he, mul_smul, Algebra.smul_def ((p : ℚ_[p]) ^ _), map_pow, map_natCast,
      ←mul_assoc, ←pow_add,
      show u + c.fee s + k + fee ε s + c.depth s J = (s.b-d) + (k + fee ε s)
        from by rw [h.hit hw]; omega,
      pow_add (p : Plus p) (s.b-d), mul_assoc]
    exact (Rep.p_pow _).mul hz
  · refine ⟨0, ?_, fun _ => rfl, fun hw' => (hw hw').elim⟩
    rw [mul_zero]
    apply rep_error_zero hf D.shallow.deep
    intro hn
    have hh := (Nat.cast_le (α := ℝ)).mpr (h.center hn hw)
    simpa only [Column.depth, span, Nat.cast_zero, mul_zero, sub_zero, mul_assoc, Nat.cast_add,
      Nat.cast_mul, Nat.cast_sub (show 1 ≤ J by omega), Nat.cast_one] using hh

variable {B : Blocks p}

lemma rep_equation {P : Template p B.X} {a : Side} {g : Gp p} {y w : AinfC p}
    {e : Matrix B.X B.X (AinfC p)}
    (hy : Rep s a y (p^(u + fee ε s) * P.y g))
    (hw : Rep s a w (p^(c.fee s + k) * T p ^ c.r))
    (he : ∀ i j, Rep s a (e i j) (error P s ε u k c g i j)) (i j) :
    Rep s a (((y*w) • ρ B (here g) + e * ρ B (here g)) i j)
      (p^(u + c.fee s + k + fee ε s) * P.x (ρQ B) c.r c.n g i j) := by
  let M := (ρQ B g).map (algebraMap ℚ_[p] (Plus p))
  have hm (i j) : Rep s a (ρ B (here g) i j) (M i j) := Rep.int _
  rw [Template.x, sub_eq_add_neg, ← neg_smul, Matrix.add_mul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.add_apply, Matrix.add_apply, mul_add]
  apply Rep.add
  · rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, ←mul_assoc]
    apply Rep.mul _ (hm i j)
    rw [show u + c.fee s + k + fee ε s = (u + fee ε s) + (c.fee s + k) by omega,
      pow_add, mul_comm (T p ^ _), mul_mul_mul_comm]
    exact hy.mul hw
  · rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    apply Rep.sum
    intro l _
    rw [←mul_assoc]
    exact (he i l).mul (hm l j)

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole
