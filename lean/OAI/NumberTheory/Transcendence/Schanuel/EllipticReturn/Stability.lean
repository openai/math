module

public import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Theta

/-!
# Stability of near-optimal states

The midpoint inequality bounds the distance between near-optimal states
for a single label or a pair of labels.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Seed

open StateSpace Circuit Return CAT DigitPhase
open scoped MatrixGroups

namespace ThetaScale

variable {C₀ : ℝ} (F : ThetaScale C₀)

/-- Single-wire query. -/
def ask : ℂ → Line F.n → ℂ := tone F.lo

/-- Step reading: low digits cold, high digits hot. -/
def step : F.A (Line F.n) := DigitPhase.step F.A F.lo F.hi F.split

/-- Near the condenser optimum on one wire. -/
structure NearOptimal (v : ℂ) (x : F.A (Line F.n)) : Prop where
  lower : Lower 0 x
  pay : F.T.pay x (F.ask v) ≤ F.m
  dist_le : dist x F.step ≤ F.R + F.m

def R₂ := √(2 * Real.log F.k)

def step₂ : F.A (LinePair F.n) := F.step ⊠ F.step

/-- Near the condenser optimum on two wires, with more leeway in the costs. -/
structure PairNearOptimal (v w : ℂ) (x : F.A (LinePair F.n)) : Prop where
  lower : Lower 0 x
  pay : F.T.pay x (fun y => F.ask v y.1) ≤ 4 * F.m
  pay' : F.T.pay x (fun y => F.ask w y.2) ≤ 4 * F.m
  dist_le : dist x F.step₂ ≤ F.R₂ + 4 * F.m

lemma R₂₀ : 0 ≤ F.R₂ := Real.sqrt_nonneg _
lemma R₂_sq : F.R₂ ^ 2 = 2 * F.R ^ 2 := by
  rw [R₂, ← F.R_sq, Real.sq_sqrt]; positivity
lemma R_le_R₂ : F.R ≤ F.R₂ :=
  le_of_sq_le_sq (by rw [F.R₂_sq]; nlinarith) F.R₂₀
lemma R₂_le : F.R₂ ≤ 2 * F.R :=
  le_of_sq_le_sq (by rw [F.R₂_sq]; nlinarith) (by linarith [F.R₀])

lemma pair_dist_le {x y : F.A (Line F.n)}
    (hx : dist x F.step ≤ F.R + F.m) (hy : dist y F.step ≤ F.R + F.m) :
    dist (x ⊠ y) F.step₂ ≤ F.R₂ + 2 * F.m := by
  apply le_of_sq_le_sq _ (by linarith [F.R₂₀, F.m₀])
  rw [step₂, sq_pack]
  apply (add_le_add (pow_le_pow_left₀ dist_nonneg hx 2)
    (pow_le_pow_left₀ dist_nonneg hy 2)).trans
  linarith only [sq_nonneg F.m, F.R₂_sq, mul_le_mul_of_nonneg_right F.R_le_R₂ F.m₀.le]

theorem NearOptimal.pair [ControlLaw] {F : ThetaScale C₀} {v w} {x y} (hx : F.NearOptimal v x)
    (hy : F.NearOptimal w y) : F.PairNearOptimal v w (x ⊠ y) where
  lower := Lower.pack hx.lower hy.lower
  pay := by rw [F.T.pay_left]; linarith [hx.pay, F.m₀]
  pay' := by rw [F.T.pay_right]; linarith [hy.pay, F.m₀]
  dist_le := (F.pair_dist_le hx.dist_le hy.dist_le).trans (by linarith [F.m₀])

lemma spark_nearOptimal [DigitPhase.Facts] (C₀ : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (F : ThetaScale C₀), B ≤ F.m →
      ∀ s, F.NearOptimal (twist s Complex.I) (F.spark s) := by
  obtain ⟨B, hB, h⟩ := DigitPhase.Facts.spark_ok C₀
  refine ⟨B, hB, ?_⟩
  intro F hm s
  have g := h F.T s _ _ F.split
  refine ⟨g.lower, g.pay.trans hm, ?_⟩
  apply le_of_sq_le_sq _ (by linarith [F.R₀, F.m₀])
  apply g.dist_sq.trans
  rw [← F.R_sq]; nlinarith only [F.R₀, hB, hm]

private lemma pay_mid {x y : F.A (LinePair F.n)} {q : LinePair F.n → ℂ}
    (hx : F.T.pay x q ≤ 4 * F.m) (hy : F.T.pay y q ≤ 4 * F.m) :
    F.T.pay (chord x y halfTime) q ≤ 4 * F.m := by
  have h := F.T.pay_chord x y q halfTime
  rw [coe_halfTime] at h
  linarith

private lemma cn_cost {x y : F.A (LinePair F.n)}
    (hx : dist x F.step₂ ≤ F.R₂ + 4 * F.m)
    (hy : dist y F.step₂ ≤ F.R₂ + 4 * F.m)
    (h : F.R₂ ≤ dist (chord x y halfTime) F.step₂ + 1200 * F.m) :
    dist x y ≤ 200 * F.loss := by
  have hmid : F.R₂ ^ 2 ≤ dist (chord x y halfTime) F.step₂ ^ 2 +
      2400 * F.m * F.R₂ := by
    nlinarith only [mul_le_mul_of_nonneg_right h F.R₂₀,
      sq_nonneg (dist (chord x y halfTime) F.step₂ - F.R₂)]
  have hc := cn x y halfTime F.step₂
  rw [dist_comm _ x, dist_comm _ y, dist_comm F.step₂, coe_halfTime] at hc
  apply le_of_sq_le_sq _ (by linarith [F.loss₀])
  rw [mul_pow, F.loss_sq]
  linarith only [pow_le_pow_left₀ dist_nonneg hx 2, pow_le_pow_left₀ dist_nonneg hy 2, hmid, hc,
    mul_nonneg F.m₀.le F.R₀.le, mul_le_mul_of_nonneg_left F.R₂_le F.m₀.le,
    mul_le_mul_of_nonneg_left F.m_le F.m₀.le]

variable [ControlLaw] [DigitPhase.Facts]

theorem PairNearOptimal.close {F : ThetaScale C₀} {v w} {x y} (hx : F.PairNearOptimal v w x)
    (hy : F.PairNearOptimal v w y) (hv : ‖v‖ ≤ 4) (hw : ‖w‖ ≤ 4) :
    dist x y ≤ 200 * F.loss := by
  apply F.cn_cost hx.dist_le hy.dist_le
  have hm : Lower 0 (chord x y halfTime) := Lower.chord hx.lower hy.lower halfTime
  refine (DigitPhase.Facts.pair_gain F.T _ _ F.split F.lk hv hw hm).trans
    (add_le_add le_rfl ?_)
  apply (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl (F.pay_mid hx.pay hy.pay))
      (F.pay_mid hx.pay' hy.pay')) (by norm_num)).trans
  linarith [F.m₁]

theorem NearOptimal.close {F : ThetaScale C₀} {v} {x y} (hx : F.NearOptimal v x)
    (hy : F.NearOptimal v y) (hv : ‖v‖ ≤ 4) : dist x y ≤ 200 * F.loss := by
  refine le_trans ?_ ((hx.pair hx).close (hy.pair hy) hv hv)
  apply le_of_sq_le_sq _ dist_nonneg
  rw [sq_pack]
  exact le_add_of_nonneg_right (sq_nonneg _)

end ThetaScale

/-! Integral action on one label. -/

open Matrix

/-- Axis order for elliptic coordinates (`y,x`). -/
def axis (n : ℕ) : Line n ≃+ Chip n (Fin 2) :=
  AddEquiv.prodComm.trans (LinearEquiv.finTwoArrow ℤ (Bits n)).symm.toAddEquiv

@[simp] theorem axis_zero (n : ℕ) (x : Line n) : axis n x 0 = x.2 := rfl
@[simp] theorem axis_one (n : ℕ) (x : Line n) : axis n x 1 = x.1 := rfl

/-- Contragredient action (on labels). -/
def motion (n : ℕ) : SL(2, ℤ) →* Equiv.Perm (Line n) :=
  (axis n).symm.toEquiv.permCongrHom.toMonoidHom.comp <|
  (MulAction.toPermHom (GL (Fin 2) (Bits n)) (Chip n (Fin 2))).comp <|
  (GeneralLinearGroup.map (Int.castRingHom _)).comp <|
  Groups.glDual.comp SpecialLinearGroup.toGL

theorem motion_apply {n} (γ : SL(2, ℤ)) (x : Line n) :
    motion n γ x = (axis n).symm ((γ⁻¹).valᵀ.map Int.cast *ᵥ axis n x) := rfl

theorem axis_motion {n} (γ : SL(2, ℤ)) (x : Line n) :
    axis n (motion n γ x) = (γ⁻¹).valᵀ.map Int.cast *ᵥ axis n x := by
  rw [motion_apply, AddEquiv.apply_symm_apply]

theorem motion_add {n} (γ : SL(2, ℤ)) (x y : Line n) :
    motion n γ (x + y) = motion n γ x + motion n γ y := by simp [motion_apply, mulVec_add]

structure Service {C₀ : ℝ} (F : ThetaScale C₀) (S : Set SL(2, ℤ)) (C : ℝ)
    (x : CompactRegion → F.A (Line F.n)) : Prop where
  nearOptimal (a : CompactRegion) : F.NearOptimal a.1 (x a)
  transport {ε a b p} (r : TileReturn S F.H F.Y ε a b p) :
    dist (p.run (fun g => run (motion F.n g)) (x a)) (x b)
      ≤ C * (F.loss + ε * F.R)

/-- Transport for a single label. -/
def SingleReturn : Prop :=
  ∀ C₀ : ℝ, 1 ≤ C₀ →
  ∀ S : Set SL(2, ℤ), S.Finite →
  ∃ C : ℝ, 1 ≤ C ∧ ∀ F : ThetaScale C₀, F.Room C → ∃ x, Service F S C x

lemma eps_nonneg {S H Y ε a b p} (r : TileReturn S H Y ε a b p) : 0 ≤ ε :=
  (MeasureTheory.integral_nonneg r.nonneg).trans r.mean
