module

public import OAI.NumberTheory.Langlands.BTEnergy
public import OAI.NumberTheory.Langlands.LMS.IsPotential.Potential

/-!
# Potential for mixed BT metric cross terms

Fix points Z,A,B and upper clipping operation U_a := (A−a) ⊔ Z,
V_b similarly on B. F(a,b) := gap(U_a,Z)−gap(U_a,V_b)
= rank(U_a ⊓ V_b)−rank(Z). Then

* V(a,b) := (d²(U_a,Z)+d²(V_b,Z)−d²(U_a,V_b))/2

admits a potential decomposition (`IsPotential`) into horizontal
and vertical tails of F. For the horizontal component use
(sqGap(U_a,Z)−sqGap(U_a,V_b))/2 and the shift formula, likewise vertical.

Thus V determines F if vanishing along positive diagonals.
Application: convolution from pure system mixed metric.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.GapPotential
open MeasureTheory Set

variable {X : Type*} [Lattice X] [Ranked X] [BT X]
variable (z x y : X)

def above (a : ℝ) : X := shift x (-a) ⊔ z

theorem le_above (a : ℝ) : z ≤ above z x a := le_sup_right

theorem gap_above (a : ℝ) (hy : z ≤ y) :
    gap (above z x a) y = gap x (shift y a) := by
  rw [above, BT.gap_sup_of_le _ hy, gap_shift_right]

theorem rk_above (a : ℝ) :
    rk (above z x a) - rk z = gap x (shift z a) := by
  rw [← gap_above _ _ _ _ le_rfl, gap, inf_eq_right.mpr (le_above ..)]

def f (a b : ℝ) : ℝ :=
  gap x (shift z a) - gap x (shift (above z y b) a)

def g (a b : ℝ) : ℝ :=
  ∫ s in Ioi a, f z x y s b


theorem f_eq (a b : ℝ) :
    f z x y a b = rk (above z x a ⊓ above z y b) - rk z := by
  rw [f, ← rk_above, ← gap_above _ _ _ _ (le_above ..), gap]
  ring

theorem f_symm (a b : ℝ) : f z x y a b = f z y x b a := by
  rw [f_eq, f_eq, inf_comm]

theorem f_nonneg (a b : ℝ) : 0 ≤ f z x y a b := by
  rw [f_eq]
  exact sub_nonneg.mpr (rk_mono (le_inf (le_above ..) (le_above ..)))

theorem f_antitone (b : ℝ) : Antitone (f z x y · b) := by
  intro s t h
  change f z x y t b ≤ f z x y s b
  rw [f_eq, f_eq]
  have hu : above z x t ≤ above z x s :=
    sup_le_sup (shift_mono_right x (neg_le_neg h)) le_rfl
  exact sub_le_sub (rk_mono (inf_le_inf hu le_rfl)) le_rfl

theorem g_nonneg (a b : ℝ) : 0 ≤ g z x y a b :=
  integral_nonneg fun _ => f_nonneg ..

private theorem sqGap_above (a : ℝ) (hy : z ≤ y) :
    sqGap (above z x a) y = sqGap x (shift y a) := by
  rw [above, sqGap_sup_of_le _ hy, sqGap_shift_left, neg_neg]

theorem g_eq (a b : ℝ) :
    g z x y a b =
      (sqGap (above z x a) z - sqGap (above z x a) (above z y b)) / 2 := by
  unfold g f
  rw [sqGap_above _ _ _ _ le_rfl, sqGap_above _ _ _ _ (le_above ..),
    sqGap_shift_right, sqGap_shift_right,
    integral_sub (integrableOn_gap_shift ..) (integrableOn_gap_shift ..)]
  ring

private theorem hor_aux (F : ℝ → ℝ) (hF : Antitone F)
    (hi : ∀ a, IntegrableOn F (Ioi a)) (a s : ℝ) :
    (∫ t in Ioi a, F t) - ∫ t in Ioi s, F t ≤ (s - a) * F a := by
  rw [← smul_eq_mul, ← intervalIntegral.integral_const]
  rcases le_total a s with h|h
  · rw [intervalIntegral.integral_Ioi_sub_Ioi (hi a) h]
    exact intervalIntegral.integral_mono_on h hF.intervalIntegrable
      intervalIntegrable_const fun _ ht => hF ht.1
  · rw [intervalIntegral.integral_symm]
    rw [← neg_le_neg_iff, neg_neg, neg_sub, intervalIntegral.integral_Ioi_sub_Ioi (hi s) h]
    exact intervalIntegral.integral_mono_on h intervalIntegrable_const
      hF.intervalIntegrable fun _ ht => hF ht.2

theorem hor (a b s : ℝ) : g z x y a b - g z x y s b ≤ (s - a) * f z x y a b := by
  apply hor_aux _ (f_antitone ..)
  intro r
  exact (integrableOn_gap_shift ..).sub (integrableOn_gap_shift ..)

theorem isPotential {V : ℝ → ℝ → ℝ}
    (hv : ∀ a b, V a b =
      (d₂ (above z x a) z ^ 2 + d₂ (above z y b) z ^ 2 -
        d₂ (above z x a) (above z y b) ^ 2) / 2) :
    IsPotential V (g z x y) (fun a b => g z y x b a) (f z x y) where
  f_nonneg := f_nonneg z x y
  g_nonneg := g_nonneg z x y
  h_nonneg _ _ := g_nonneg ..
  add a b := by
    rw [g_eq, g_eq, hv, d₂_sq, d₂_sq, d₂_sq,
      sqGap_of_le (le_above ..), sqGap_of_le (le_above ..)]
    ring
  hor := hor z x y
  ver a b t := by rw [f_symm]; exact hor ..

/-- Remove the clipping by taking `t` large. -/
theorem estimate (s t : ℝ) :
    |gap x (shift y s) -
      (gap x (shift z (s - t)) - f z x y (s - t) (-t))| ≤
      gap z (shift y t) := by
  rw [f, sub_sub_cancel]
  have hy : shift y t ≤ above z y (-t) := by rw [above, neg_neg]; exact le_sup_left
  have hs : shift y s = shift (shift y t) (s - t) := by
    rw [shift_shift]; congr 1; ring
  rw [hs, abs_of_nonneg (sub_nonneg.mpr (gap_anti_right (shift_mono_left _ hy) x))]
  rw [sub_le_iff_le_add', ← BT.gap_sup_of_le z (y := shift y t) le_rfl]
  have he : z ⊔ shift y t = above z y (-t) := by rw [above, neg_neg, sup_comm]
  rw [he, ← gap_shift_shift (above z y (-t)) (shift y t) (s - t)]
  exact gap_triangle ..

end OAI.NumberTheory.Langlands.LMS.GapPotential
