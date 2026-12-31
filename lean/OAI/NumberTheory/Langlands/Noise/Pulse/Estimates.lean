module

public import OAI.NumberTheory.Langlands.Noise.Price
public import OAI.NumberTheory.Langlands.Noise.Pulse.Shape

/-!
# Price and displacement estimates for moderate cooling
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Noise.Pulse

open ArithmeticGeometry.Langlands

open EN Probability.Langlands.Cov Lab

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {S : Setup E K} {k D : ℕ} (P : Palette S k D)

local notation "W" => Word K k
local notation "L" => ofFinite W
local notation "LL" => Lab.prod L L
local notation "Idx" => Unit ⊕ Unit

private def pack : Gate (stack (Idx) W) LL :=
  sumGate.trans (singleGate.prod singleGate)

private def levels (i j : ℕ) : Idx → ℕ := Sum.elim (fun _ ↦ i) (fun _ ↦ j)

private def pair (G : Geo finiteKit) (i j : ℕ) (Q : Point (Idx)) : State G LL :=
  push pack (P.profile G (levels i j) Q)

variable {P} {i j : ℕ} {G : Geo finiteKit} (hP : P.Good 2) (hG : Physical G)

private theorem levels_ok (hi : Level k i) (hj : Level k j) :
    ∀ u, Level k (levels i j u) :=
  Sum.forall.mpr ⟨fun _ ↦ hi, fun _ ↦ hj⟩

include hP hG

private theorem pair_split (Q : Point Unit) (t : ℝ) :
    pair P G i j (Q.prod (diag (fun _ ↦ t))) =
    push singleGate (P.profile G (fun _ ↦ i) Q) ⊗ₑ P.scalar G j t := by
  rw [pair, pack, levels, push_trans, hP.prod hG, push_prod]
  rfl

private theorem pair_joint (t : ℝ) :
    pair P G i j (joint t) = P.scalar G i (-t) ⊗ₑ P.scalar G j 0 :=
  pair_split hP hG _ _

private theorem low (hi : Level k i) (hj : Level k j)
    {Q} (hQ : Fits k Q) {z f} (hf : P.Arrow i j z f) :
    dist (push (signal f) (pair P G i j Q)) (pair P G i j (lower (cell z) • Q)) ≤
      speed G K k * tiny k := by
  let m := fun x : Unit → W => fun _ : Unit ↦ f (x ())
  have e : pack.trans (signal f) = (lowerGate m).trans pack := Gate.ext fun x ↦ rfl
  rw [pair, pair, ← push_trans, e, push_trans, dist_push]
  refine hP.lower_est hG (by simp) (by simp) (levels_ok hi hj) hQ ?_
  exact ⟨fun _ _ ↦ f, fun _ _ ↦ hf, by simp [m]⟩

private theorem up (hi : Level k i) (hj : Level k j)
    {Q} (hQ : Fits k Q) {w : ℂ} (hw : ‖w‖ ≤ bound k) :
    ∃ g : Gate LL LL, (∀ x, (g x).2 = x.2) ∧
      dist (push g (pair P G i j Q)) (pair P G i j (upper (cell w) • Q)) ≤
        speed G K k * tiny k := by
  let f := P.lin w
  let m := fun x : Unit → W => fun _ : Unit ↦ f (x ())
  let g := (Gate.swap L L).trans ((signal f).trans (.swap L L))
  refine ⟨g, fun _ ↦ rfl, ?_⟩
  have e : pack.trans g = (upperGate m).trans pack := Gate.ext fun x ↦ rfl
  rw [pair, pair, ← push_trans, e, push_trans, dist_push]
  refine hP.upper_est hG (by simp) (by simp) (levels_ok hi hj) hQ ?_
  exact ⟨fun _ _ ↦ f, fun _ _ ↦ .lin hw, by simp [m]⟩

local notation "V" => speed G K k

/-- Approximation after the global temperature reset. -/
private theorem near (hi : Level k i)
    {s a : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (ht : s + a ≤ (k : ℝ) ^ (0.87 : ℝ)) :
    dist (warm (P.scalar G i (-a)) s ⊗ₑ P.scalar G j 0) (pair P G i j (joint (s+a))) ≤
      V * (loss k * s) := by
  rw [pair_joint hP hG, dist_tens_tens_right]
  have h := hP.scalar_warm hG hi (t := -a) (s := -(s+a))
    (abs_le.mpr (by constructor <;> linarith)) (by rwa [abs_neg, abs_of_nonneg (add_nonneg hs ha)])
  rwa [show -a - _ = s by ring, abs_of_nonneg hs] at h

public theorem estimates (hi : Level k i) (hj : Level k j)
    {s a : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a)
    (ht : s + a ≤ (k : ℝ) ^ (0.87 : ℝ))
    (hk : 5 ≤ (k : ℝ) ^ (0.87 : ℝ))
    (hb : (Real.exp (2*(s+a)) + 1)*5^2 ≤ bound k)
    {z f} (hf : P.Arrow i j z f) (hz : ‖z‖ ≤ 3) :
    let x := P.scalar G i (-a)
    let y := warm (P.scalar G j 0) (-s)
    let Q := joint (s+a)
    fee (signal f) x y ≤
      V^2 * (reg (s+a) z + (loss k * (5+s) + 2 * tiny k)) ∧
    dist (x ⊗ₑ y) (push (signal f) (x ⊗ₑ y)) ≤
      V * ((1+loss k) * dist Q (lower (cell z) • Q)
        + 2 * (loss k * s + tiny k)) := by
  intro x y Q
  let X := warm x s
  let Y := P.scalar G j 0
  have e : warm y s = Y := warm_warm_neg ..
  have hc := add_nonneg hs ha
  have hQ : Fits k Q := by
    have h := (small_joint hc).mono (show _ ≤ bound k by
      linarith [Real.exp_pos (2*(s+a))])
    exact ⟨h.norm_le, h.inv_le⟩
  let R := lower (cell z) • Q
  have hR : Fits k R :=
    let h := (small_lower_joint hc hz).mono hb
    ⟨h.norm_le, h.inv_le⟩
  have hv : 0 ≤ V := Real.sqrt_nonneg _
  have hx : dist (X ⊗ₑ Y) (pair P G i j Q) ≤ V * (loss k * s) :=
    near hP hG hi hs ha ht
  have hr :
      dist (push (signal f) (X ⊗ₑ Y)) (pair P G i j R) ≤ V * (loss k*s + tiny k) := by
    apply (dist_triangle _ (push (signal f) (pair P G i j Q)) _).trans
    rw [dist_push, mul_add]
    exact add_le_add hx (low hP hG hi hj hQ hf)
  constructor
  · rw [← fee_warm _ _ _ s, e]
    obtain ⟨w,U,hw,ew⟩ := orthogonalize hc hz
    have hwb : ‖w‖ ≤ bound k := by linarith only [hw, hb, Real.exp_pos (2*(s+a))]
    obtain ⟨g,hg,hg'⟩ := up hP hG hi hj hR hwb
    let u := push singleGate (P.profile G (fun _ ↦ i) U)
    let r := reg (s+a) z
    let v := P.scalar G j r
    have hd :
        dist (u ⊗ₑ v) (push ((signal f).trans g) (X ⊗ₑ Y)) ≤
        V * (loss k*s + tiny k) + V * tiny k := by
      rw [push_trans, dist_comm]
      apply (dist_triangle _ (push g (pair P G i j R)) _).trans
      rw [dist_push]
      change upper (cell w) • R = _ at ew
      rw [ew, pair_split hP hG] at hg'
      exact add_le_add hr hg'
    have hf₁ := (le_abs_self _).trans <|
      (fee_compare ((signal f).trans g) X Y u v).trans
        (mul_le_mul_of_nonneg_right hd hv)
    rw [fee_trans _ _ _ _ hg, show √(rate G L) = V from rfl] at hf₁
    have h5 : |r| ≤ 5 := (abs_of_nonneg (reg_nonneg ..)).le.trans (reg_small hc hz)
    have dh := hP.scalar_warm hG hj (t := 0) (s := r) (by rw [abs_zero]; positivity)
      (h5.trans hk)
    rw [zero_sub, abs_neg] at dh
    have dh' := dh.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h5 (loss_nonneg k)) hv)
    have hf₂ : lon (warm Y (-r)) - lon v ≤ V * (loss k * 5) * V :=
      (le_abs_self _).trans ((abs_lon_sub_le ..).trans (mul_le_mul_of_nonneg_right dh' hv))
    have vs : rate G L = V^2 := (Real.sq_sqrt (rate_nonneg ..)).symm
    rw [lon_warm, vs] at hf₂
    change fee (signal f) X Y ≤ V^2 * (r + _)
    linear_combination hf₁ + hf₂
  · rw [← dist_warm _ _ s, ← push_warm, warm_tens, e]
    apply (dist_triangle _ (pair P G i j Q) _).trans
    apply (add_le_add hx (dist_triangle _ (pair P G i j R) _)).trans
    change _ ≤ V * ((1+loss k)*dist Q R + _)
    have hdist : dist (pair P G i j Q) (pair P G i j R) - V * dist Q R ≤
        V * (loss k * dist Q R + tiny k) := by
      rw [pair, pair, dist_push]
      exact (le_abs_self _).trans
        (hP.dist_est hG (by simp) (levels_ok hi hj) hQ hR)
    rw [dist_comm (pair P G i j R)]
    linear_combination hdist + hr

end OAI.NumberTheory.Langlands.Noise.Pulse
