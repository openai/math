module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Flip
public import OAI.NumberTheory.Langlands.LMS.JAPI
public import OAI.NumberTheory.Langlands.EN.Print
import OAI.NumberTheory.Langlands.EN.Print.PrintMetric
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.LMS.Cross
import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-!
# Double a sensor register to bound charge

Abstract form: auxiliary score earns the sensor longitude,
and adjoining that score makes the passing gate preserve
the charged score.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open EN _root_.Filter

variable {C : Ac.{0}} [Tensor C] [Rows C] {K : LabelKit}
    {F : SGFun K.groupoid (Row.core C)}
    {G L : LMS C} {H : Geo K}
    (s : G.Solar L) (P : EN.Print H L F 1)
    (D E : ALab K)

def duet (F : SGFun K.groupoid (Row.core C)) (D E : ALab K) :
    (F.row (D.lab.prod E.lab) * F.row D.lab).Iso
      (F.row (D.lab.prod E.lab) * F.row D.lab) :=
  (F.mulIso ..).trans ((F.iso (overturn D E)).trans (F.mulIso ..).symm)

def bench (X : Row C) (x y : State H D.lab) :
    L (X * (F.row (D.lab.prod E.lab) * F.row D.lab)) :=
  L.mul 0 (L.mul (P (x ⊗ₑ 0)) (P y))

lemma duet_mid (X : Row C) (x : State H D.lab) (hx : Soft D x) :
    interp (bench P D E X x 0)
      (L.act ((Row.Iso.refl X).mul (duet F D E)) (bench P D E X x 0)) (1/2) =
      bench P D E X (interp 0 x (1/2)) (interp 0 x (1/2)) := by
  unfold bench
  rw [L.act_mul,L.act_zero, ← L.mul_interp,interp_self]
  congr 1
  apply L.act_injective (F.mulIso ..)
  rw [L.act_interp,duet,L.act_trans,L.act_trans,L.act_act_symm,
    ← P.map_tens, ← P.map_tens, ← P.map_push, ← P.map_interp, overturn_mid D E x hx]

lemma via_mid (l : s.Laws) {A : Row C} (e : A.Iso A) (g : G A)
    (hg : G.act e g = g) (z : L A) :
    s.J g z ≤ s.J g (interp z (L.act e z) (1/2)) := by
  have h := (s.dir g).busemann_interp_le 0 z (L.act e z) (t := 1/2) (by norm_num) (by norm_num)
  have a := l.J_act e g z
  rw [hg,l.J_eq,l.J_eq] at a
  rw [l.J_eq,l.J_eq]
  linarith

private lemma iterate_half (j : State H D.lab → ℝ) (c d : ℝ)
    (step : ∀ x, Soft D x →
      j x ≤ j (interp 0 x (1/2)) + c * lon (interp 0 x (1/2)))
    (bound : ∀ x, j x ≤ d * dist x 0) (x : State H D.lab) (hx : Soft D x) :
    j x ≤ c * lon x := by
  have est (n : ℕ) : j x - c * lon x ≤ (1/2)^n * (d * dist x 0 - c * lon x) := by
    induction n generalizing x with
    | zero => simpa using bound x
    | succ n ih =>
      have a := step x hx
      have b := ih _ hx.half
      have hp : (0:ℝ) ≤ 1/2 := by norm_num
      have hq : (1:ℝ)/2 ≤ 1 := by norm_num
      rw [lon_interp _ _ hp hq, lon_zero] at a b
      rw [dist_interp_left _ _ hp hq,dist_comm 0 x] at b
      rw [pow_succ]
      linear_combination a + b
  rw [← sub_nonpos]
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).mul_const (d * dist x 0 - c * lon x)
  rw [zero_mul] at h
  exact ge_of_tendsto' h est

section

variable [G.Pure] {X : Row C} (f : G (X * F.row (D.lab.prod E.lab))) (k : G (F.row D.lab))

lemma pay_double (l : s.Laws) (c : ℝ) (earn : ∀ y, s.J k (P y) = c * lon y)
    (inv :
      let joint := G.act (.mulAssoc ..) (G.mul f k)
      G.act ((Row.Iso.refl X).mul (duet F D E)) joint = joint)
    (x : State H D.lab) (hx : Soft D x) :
    s.J f (L.mul 0 (P (x ⊗ₑ 0))) ≤ c * lon x := by
  refine iterate_half D (fun y => s.J f (L.mul 0 (P (y ⊗ₑ 0)))) c (dist f 0) ?_ ?_ x hx
  · have split (u v : State H D.lab) :
        s.J (G.act (.mulAssoc ..) (G.mul f k)) (bench P D E X u v) =
        s.J f (L.mul 0 (P (u ⊗ₑ 0))) + c * lon v := by
      rw [bench, ← L.act_mulAssoc,l.J_act,l.J_mul,earn,L.rk_mul,
        (P.centered _).rk_eq,(P.centered _).rk_eq,L.rk_zero]
      ring
    intro u hu
    have h := via_mid s l _ _ inv (bench P D E X u 0)
    rwa [duet_mid _ _ _ _ _ hu,split,split,lon_zero,mul_zero,add_zero] at h
  · intro u
    refine (l.J_le ..).trans_eq ?_
    congr 1
    rw [← L.mul_zero_zero X, L.dist_mul_right, ← P.map_zero, P.dist_eq,
      ← zero_tens_zero H D.lab E.lab, dist_tens_tens_right]
    simp

end

lemma print_earn {G' : Geo K} [IsCone G'] [G.Cone] (Q : EN.Print G' G F 1)
    (l : s.Laws) {A : Lab K} (h : ∀ t, s (Q (anchor G' A t)) = P (anchor H A t))
    (hr : rate H A = rate G' A)
    (c : ℝ) (y : State H A) :
    s.J (Q (anchor G' A c)) (P y) = c * lon y := by
  apply tendsto_nhds_unique (l.J_seq ..)
  have t := tendsto_const_nhds (x := c * lon y) |>.sub
    (tendsto_inv_atTop_zero.const_mul (dist y 0 ^ 2 / 2))
  rw [mul_zero,sub_zero] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with r hr'
  rw [Q.norm_sq,dist_anchor_zero_sq, ← Q.map_dilate,dilate_anchor _ _ _ hr'.le,
    h,P.dist_sq,dist_comm _ y,dist_anchor_sq,hr,show (1 : PosReal).val = 1 from rfl]
  field_simp
  ring

lemma duet_fixed {x : State H (D.lab.prod E.lab)} {y : State H D.lab}
    (h : push (overturn D E) (x ⊗ₑ y) = x ⊗ₑ y) :
    L.act (duet F D E) (L.mul (P x) (P y)) = L.mul (P x) (P y) := by
  rw [duet,L.act_trans,L.act_trans, ← P.map_tens, ← P.map_push,h,P.map_tens,L.act_symm_act]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
