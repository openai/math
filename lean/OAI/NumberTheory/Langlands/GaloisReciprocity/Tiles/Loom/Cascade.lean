module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Loom.Quadrature
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.ClockOps
import Mathlib.Data.Nat.Log

/-!
# Bisection along short moves
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Loom

open Analysis.Langlands
open Logic.Langlands.Pulse

private lemma amplify {x y e : ℝ} (hx : 0 ≤ x) (he : 0 ≤ e)
    (g : x ≤ √2 * y + e) :
    (x + 4*e)^2 ≤ 2 * (y + 4*e)^2 := by
  have s : 5/4 ≤ √(2:ℝ) := by
    apply (Real.le_sqrt (by norm_num) (by norm_num)).mpr
    norm_num
  calc
    _ ≤ (√2 * (y+4*e))^2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) _
    _ = _ := by rw [mul_pow,Real.sq_sqrt]; norm_num

lemma bisect {n : ℕ} {d : Fin (n+1) → Fin (n+1) → ℝ} {e : ℝ} (he : 0 ≤ e)
    (hd : ∀ i j, 0 ≤ d i j) (short : ∀ i j : Fin (n+1), i.val ≤ j.val → j.val ≤ i.val+1 → d i j ≤ e)
    (long : ∀ i j k, d i k ≤ √2 * max (d i j) (d j k) + e) :
    (d 0 (Fin.last n))^2 ≤ 50*((n:ℝ)+1) * e^2 := by
  have ind (h : ℕ) (i k : Fin (n+1)) (ik : i.val ≤ k.val) (hk : k.val ≤ i.val+2^h) :
      (d i k + 4*e)^2 ≤ 2^h * (5*e)^2 := by
    induction h generalizing i k with
    | zero =>
      rw [pow_zero,one_mul]
      exact pow_le_pow_left₀ (add_nonneg (hd i k) (by positivity))
        (by linarith [short i k ik hk]) _
    | succ h ih =>
      rw [pow_succ] at hk
      let j : Fin (n+1) := ⟨(i.val+k.val)/2,by omega⟩
      refine (amplify (hd i k) he (long i j k)).trans ?_
      rw [pow_succ' _ h,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rcases max_choice (d i j) (d j k) with g|g
      · rw [g]; exact ih i j (by dsimp [j]; omega) (by dsimp [j]; omega)
      · rw [g]; exact ih j k (by dsimp [j]; omega) (by dsimp [j]; omega)
  let h := Nat.log 2 (n+1)
  have a : n+1 < 2^(h+1) := Nat.lt_pow_succ_log_self (by decide) _
  have b : (2:ℝ)^h ≤ (n:ℝ)+1 := by exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
  calc
    _ ≤ (_ + 4*e)^2 := pow_le_pow_left₀ (hd ..) (le_add_of_nonneg_right (by positivity)) _
    _ ≤ _ := ind (h+1) _ _ (by simp) (by simp; omega)
    _ ≤ _ := by rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_right b (sq_nonneg e)]

variable [Scope] [Clock] {R : ∀ [Tick], Rack} {A B : ∀ [Tick], Alphabet}
  {a : ∀ [Tick], Axis R A} {r e : HR} {p : ∀ [Tick], Two A B}
  {n : ∀ [Tick], ℕ}

private def residual {k : ℕ} (d : Fin (k+1) → Fin (k+1) → ℝ)
    (b : Fin (k+1) × Fin (k+1) × Fin (k+1)) : ℝ :=
  max 0 (max
    (d b.1 b.2.2 - √2 * max (d b.1 b.2.1) (d b.2.1 b.2.2))
    (if b.1.val ≤ b.2.2.val ∧ b.2.2.val ≤ b.1.val+1 then d b.1 b.2.2 else 0))

theorem cascade (h : Shifts a p) (mn : Moderate base (glim ((n:ℝ)+1)))
    (s : ∀ [Tick], Fin (n+1) → Knot a)
    (me : Moderate base e)
    (slant : ∀ i : ∀ [Tick], Fin (n+1), Slant r e p (s i))
    (short : ∀ i k : ∀ [Tick], Fin (n+1), Often (i.val ≤ k.val ∧ k.val ≤ i.val+1) →
      gap (s i).D (s k).D ≤ 13*e) :
    gap2 (s 0).D (s (Fin.last n)).D ≤ 50 * ink ((n:ℝ)+1) * (13*e)^2 := by
  let d : ∀ [Tick], Fin (n+1) → Fin (n+1) → ℝ := fun i k => dist (s i).D (s k).D
  obtain ⟨b,high⟩ := often_max (residual d)
  let E : ∀ [Tick], ℝ := residual d b
  have he := (slant 0).err
  have nn : 0 ≤ ink E := by apply ink_nonneg; pulse; exact le_max_left ..
  have le : ink E ≤ 13*e := by
    dsimp only [E,residual]
    rw [ink_max,ink_zero,ink_max,ink_sub,ink_std_mul,ink_max]
    refine max_le (by positivity) (max_le ?_ ?_)
    · rw [sub_le_iff_le_add']
      apply triangle h (slant b.1) (slant b.2.1) (slant b.2.2)
      · exact mul_nonneg (by pulse; exact Real.sqrt_nonneg _)
          (le_max_of_le_left (gap_nonneg ..))
      · have : (uf.std (√2))^2 = (2:HR) := by pulse; exact Real.sq_sqrt (by norm_num)
        rw [mul_pow,this,two_mul]
        exact add_le_add (pow_le_pow_left₀ (gap_nonneg ..) (le_max_left ..) _)
          (pow_le_pow_left₀ (gap_nonneg ..) (le_max_right ..) _)
    · by_cases o : Often (b.1.val ≤ b.2.2.val ∧ b.2.2.val ≤ b.1.val+1)
      · refine le_trans (ink_le ?_) (short _ _ o)
        pulse [o] with e; rw [ite_eq_left e]
      · refine le_trans (b := ink 0) (ink_le ?_) (by rw [ink_zero]; positivity)
        pulse [often_not.mpr o] with e; rw [ite_eq_right e]
  have mod : Moderate base (glim E) := by
    have : Moderate base 13 := by
      convert (limited_std 13).moderate using 1; pulse; rfl
    exact moderate_ink.mp ((this.mul me).of_le nn le)
  have ns : 0 ≤ ink ((n:ℝ)+1) := by apply ink_nonneg; pulse; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nn le _) (by positivity))
  have ms : Moderate base (glim (E^2)) := by rw [glim_pow]; exact mod.pow _
  have : uf.std 50 = (50:HR) := by pulse; rfl
  rw [mul_assoc,← ink_pow mod,← ink_mul mn ms,← this,← ink_std_mul]
  apply ink_le; pulse [high] with q
  rw [← mul_assoc]
  refine bisect (d := d) (le_max_left ..) (fun _ _ => dist_nonneg) ?_ ?_
  · intro i j h g
    refine le_trans ?_ (q (i,i,j))
    refine le_max_of_le_right (le_max_of_le_right ?_)
    rw [ite_eq_left ⟨h,g⟩]
  · intro i j k
    exact sub_le_iff_le_add'.mp
      (le_trans (le_max_of_le_right (le_max_left ..)) (q (i,j,k)))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Loom
