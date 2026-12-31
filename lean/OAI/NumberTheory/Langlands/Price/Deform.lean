module

public import OAI.NumberTheory.Langlands.Price.ScoreAPI
public import OAI.NumberTheory.Langlands.Price.Deformation.DeformationAPI
import OAI.NumberTheory.Langlands.Price.LocalDeform
import OAI.NumberTheory.Langlands.Price.Comparison
import OAI.NumberTheory.Langlands.Price.Complete

/-!
# Deformation by continuing a small deformation
-/

namespace OAI.NumberTheory.Langlands.Price

open Real

lemma step_one {h : ℝ} (hh : 0 < h) (good : ℝ → Prop) (base : good 0)
    (step : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → t-s ≤ h → good s → good t) :
    good 1 := by
  suffices ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t ≤ n*h → good t by
    obtain ⟨n,k⟩ := exists_nat_gt (1/h)
    exact this n 1 (by norm_num) le_rfl ((div_lt_iff₀ hh).mp k).le
  intro n
  induction n with
  | zero =>
    intros t ht _ w
    simp at w
    rwa [le_antisymm w ht]
  | succ n ih =>
    intros t ht h1 w
    push_cast at w
    by_cases e : t ≤ n*h
    · exact ih t ht h1 e
    · have k : 0 ≤ n*h := by positivity
      exact step _ _ k (by linarith) h1 (by linarith) (ih _ k (by linarith) le_rfl)

public theorem deform_aux [ScoreAPI]
    (sharp : ∀ {C} {P Q : Price C} {ε : ℝ}, 0 ≤ ε → P.Disp Q 1 → P.Error Q.Z ε →
      ∀ X, (1-ε) * P.mass X ≤ Q.mass X) :
    Deformation := by
  refine ⟨?_,@sharp⟩
  intro C P W ε c add hε lt err

  let Z := fun (s : ℝ) (X : C) => P.Z X + s*(W X - P.Z X)
  have charge (s) : IsCharge (Z s) := by
    intro A X B t
    dsimp [Z]
    rw [P.add t, add t]
    ring
  have diff {s t : ℝ} (le : s ≤ t) (X) :
      ‖Z t X - Z s X‖ ≤ (t-s)*(ε * P.mass X) := by
    have e : Z t X - Z s X = (↑(t-s) : ℂ)*(W X - P.Z X) := by
      dsimp [Z]; push_cast; ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr le)]
    exact mul_le_mul_of_nonneg_left (err X) (sub_nonneg.mpr le)
  have z : Z 0 = P.Z := by ext X; simp [Z]
  have err' {s} (hs : 0 ≤ s) (le : s ≤ 1) : P.Error (Z s) ε := by
    intro X
    rw [← z]
    refine (diff hs X).trans ?_
    exact mul_le_of_le_one_left (mul_nonneg hε (P.mass_nonneg _)) (by linarith)
  let α := Real.arcsin ε / π
  have a := arc_lt lt
  change α < _ at a
  obtain ⟨b,b0,b8,bα⟩ : ∃ b : ℝ, 0 < b ∧ b ≤ 1/8 ∧ α+b+α < 1 :=
    ⟨min (1/8) (1/2-α), lt_min (by norm_num) (by linarith), min_le_left .., by
      linarith [min_le_right (1/8) (1/2-α)]⟩
  have one : Z 1 = W := by funext X; dsimp [Z]; ring

  rw [← one]
  apply step_one (mul_pos b0 (sub_pos.mpr lt))
    (fun t => ∃ Q : Price C, Q.Complete ∧ Q.Z = Z t ∧ P.Disp Q α)
  · exact ⟨P,c,z.symm,(Disp.refl P).mono (arc_nonneg hε)⟩
  · rintro s t s0 le t1 w ⟨Q,cQ,zQ,dQ⟩
    have m := sharp hε (dQ.mono (by linarith)) (by rw [zQ]; exact err' s0 (le.trans t1))
    have e : Q.Error (Z t) b := by
      intro X
      rw [zQ]
      calc
        _ ≤ (t-s)*(ε*P.mass X) := diff le _
        _ ≤ (t-s)*P.mass X := mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (P.mass_nonneg _) lt.le) (by linarith)
        _ ≤ b*(1-ε)*P.mass X := mul_le_mul_of_nonneg_right w (P.mass_nonneg _)
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (m X) b0.le
    obtain ⟨R,zR,dR⟩ := exists_small cQ (charge t) (e.mono b8)
    rw [← zR] at e
    have cR := cQ.of_close (dR.close e b0.le (by linarith) (by linarith))
    have d := dQ.trans (dR.improve e b0.le (by linarith))
    refine ⟨R,cR,zR,d.improve_arc ?_ hε lt bα⟩
    rw [zR]
    exact err' (s0.trans le) t1

end OAI.NumberTheory.Langlands.Price
