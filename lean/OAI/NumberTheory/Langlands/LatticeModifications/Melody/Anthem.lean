module

public import OAI.NumberTheory.Langlands.LatticeModifications.Melody.Interlude
public import OAI.NumberTheory.Langlands.LatticeModifications.SimplexBasic
import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Polynomial model melody
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Melody


open Filter Set MeasureTheory Topology

def pterm (n : ℕ) (x : ℝ) := x ^ n / n.factorial

lemma pterm_zero (x : ℝ) : pterm 0 x = 1 := by simp [pterm]
lemma pterm_first (n : ℕ) : pterm (n+1) 0 = 0 := by simp [pterm]

lemma pterm_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (pterm (n+1)) (pterm n x) x := by
  unfold pterm
  convert! (hasDerivAt_pow (n+1) x).div_const ((n+1).factorial : ℝ) using 1
  rw [Nat.factorial_succ, Nat.add_sub_cancel]
  push_cast
  field_simp

lemma pterm_continuous (n : ℕ) : Continuous (pterm n) := by unfold pterm; fun_prop

private lemma ibp (m n : ℕ) (h : ℝ) :
    ∫ t in (0:ℝ)..h, pterm m t * pterm n (h-t) = pterm (m+n+1) h := by
  induction n generalizing m with
  | zero =>
    simp_rw [pterm_zero, mul_one, add_zero]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => pterm_deriv m t)
        ((pterm_continuous _).intervalIntegrable ..), pterm_first, sub_zero]
  | succ n ih =>
    have hw x : HasDerivAt (fun t => pterm (n+1) (h-t)) (-pterm n (h-x)) x := by
      simpa using! (pterm_deriv n _).comp x ((hasDerivAt_id' x).const_sub h)
    have e := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := h)
      (v' := fun x => -pterm n (h-x))
      (fun x _ => pterm_deriv m x) (fun x _ => hw x)
      ((pterm_continuous _).intervalIntegrable ..)
      (((pterm_continuous _).comp (continuous_const.sub continuous_id)).neg.intervalIntegrable ..)
    simp only [mul_neg, intervalIntegral.integral_neg, ih, sub_self, pterm_first,
      mul_zero, zero_mul] at e
    rw [add_right_comm m 1 n] at e
    rw [← add_assoc m n 1]
    linarith

def anthem (n : ℕ) (u : ℝ) (hu : 0 ≤ u) : Melody where
  pitch t := if t ≤ 0 then 0 else u * pterm n t
  first h := ite_eq_left h
  mono := by
    intro a b hab
    dsimp
    rcases le_total b 0 with hb | hb
    · rw [ite_eq_left hb, ite_eq_left (hab.trans hb)]
    split
    · split
      · exact le_rfl
      · unfold pterm; positivity
    next ha =>
      have ha := not_le.mp ha
      rw [ite_eq_right (ha.trans_le hab).not_ge]
      unfold pterm
      gcongr

variable {u v : ℝ}

lemma tune_anthem (n : ℕ) (hu : 0 ≤ u) (h : ℝ) :
    (anthem n u hu).tune h = u * pterm (n+1) (max h 0) := by
  rcases le_total h 0 with hh | hh
  · rw [tune_nonpos _ hh, max_eq_right hh, pterm_first, mul_zero]
  calc
    _ = ∫ t in (0:ℝ)..h, u * pterm n t := by
      rw [tune, intervalIntegral.integral_of_le hh, intervalIntegral.integral_of_le hh]
      exact setIntegral_congr_fun measurableSet_Ioc (fun _ ht => ite_eq_right ht.1.not_ge)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => pterm_deriv n t) ((pterm_continuous _).intervalIntegrable ..),
        pterm_first, sub_zero, max_eq_left hh]

lemma duo_anthem (m n : ℕ) (hu : 0 ≤ u) (hv : 0 ≤ v) (h : ℝ) :
    (anthem m u hu).duo (anthem n v hv) h =
      (anthem (m+n) (u*v) (mul_nonneg hu hv)).tune h := by
  rcases le_total h 0 with hh | hh
  · rw [tune_nonpos _ hh, duo_nonpos _ _ hh]
  calc
    _ = ∫ t in (0:ℝ)..h, (u*v) * (pterm m t * pterm n (h-t)) := by
      rw [duo, intervalIntegral.integral_of_le hh, intervalIntegral.integral_of_le hh,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      simp only [anthem, ite_eq_right ht.1.not_ge, ite_eq_right (sub_pos.mpr ht.2).not_ge]
      ring
    _ = _ := by rw [intervalIntegral.integral_const_mul, ibp, tune_anthem, max_eq_left hh]

variable {ι : Type*} [Fintype ι] {z : ι → ℝ}

lemma anthem_right (n : ℕ) (hu : 0 ≤ u) {x : ℝ} (hx : 0 < x) :
    ContinuousAt (anthem n u hu).pitch x :=
  (continuous_const.mul (pterm_continuous n)).continuousAt.congr
    ((eventually_gt_nhds hx).mono fun _ ht => (ite_eq_right ht.not_ge).symm)

def boxSong (hz : ∀ i, 0 < z i) (hu : 0 ≤ u) : Melody :=
  anthem (Fintype.card ι) (u / ∏ i, z i)
    (div_nonneg hu (Finset.prod_nonneg fun _ _ => (hz _).le))

lemma boxTune (hz : ∀ i, 0 < z i) (hu : 0 ≤ u) (h : ℝ) :
    (boxSong hz hu).tune h = u * simplexCall z h := by
  rw [boxSong, tune_anthem]; unfold pterm simplexCall; ring

lemma boxPitch (hz : ∀ i, 0 < z i) (hu : 0 ≤ u) (h : ℝ) :
    (boxSong hz hu).pitch h = u * simplexVol z h := by
  dsimp [boxSong, anthem, simplexVol, pterm]
  split <;> ring

end OAI.NumberTheory.Langlands.LatticeModifications.Melody
