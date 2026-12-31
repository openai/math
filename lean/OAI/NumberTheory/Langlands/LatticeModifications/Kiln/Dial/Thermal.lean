module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Rental
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Tuning the thermostat

For final error `ε` take team/gate steam errors `ε/4`.
Choose a small offset `q` paying within that budget at width `2*R`.
Choose grain so first differences in the fee curve fit within
`q*t/2`, where `t` is the steam tolerance.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kiln
open Filter Topology Supply Vacuum Dust
open scoped Ac

namespace Dial

variable (d : Dial) (R ε δ : ℝ)

def slope : ℝ :=
  1 + (d.degree : ℝ) * |d.coefBound| * (max 1 (2*R)) ^ d.degree

def offset := min (1/2) (ε/4 / d.bound (2*R))

abbrev tolerance := d.tol R (ε/4) δ

def room := d.offset R ε * d.tolerance R ε δ / 2

lemma slope_pos : 0 < d.slope R := by unfold slope; positivity

lemma offset_lt : d.offset R ε < 1 := (min_le_left ..).trans_lt (by norm_num)

lemma offset_fits : d.offset R ε * d.bound (2*R) ≤ ε/4 :=
  (le_div_iff₀ (d.bound_pos _)).mp (min_le_right ..)

variable {R ε δ}

lemma offset_pos (R) (h : 0 < ε) : 0 < d.offset R ε :=
  lt_min (by norm_num) (div_pos (by positivity) (d.bound_pos _))

lemma tolerance_pos (hR : 0 < R) (h : 0 < ε) (k : 0 < δ) : 0 < d.tolerance R ε δ :=
  d.tol_pos _ _ _ hR (by positivity) k

lemma room_pos (hR : 0 < R) (h : 0 < ε) (k : 0 < δ) : 0 < d.room R ε δ :=
  half_pos (mul_pos (d.offset_pos _ h) (d.tolerance_pos hR h k))

lemma room_lt (hR : 0 < R) (h : 0 < ε) (k : 0 < δ) :
    d.room R ε δ < d.offset R ε * d.tolerance R ε δ :=
  half_lt_self (mul_pos (d.offset_pos _ h) (d.tolerance_pos hR h k))

def tune : Tune where
  size := d.size
  size_pos := d.size_pos
  grain r e b := d.room r e b / d.slope r
  tol := d.room
  count r e b := d.count r (e/4) b + 1
  pos r _ _ hr he hb :=
    have x := d.room_pos hr he hb
    ⟨div_pos x (d.slope_pos r), x, Nat.succ_pos _⟩

variable {d} {P : Curve} {x y : ℝ}

lemma CurveLaw.mono (h : d.CurveLaw P) (hx : 0 < x) (xy : x ≤ y) : P x ≤ P y := by
  obtain ⟨c,hc,_,n,_,k⟩ := h
  rw [k _ hx, k _ (hx.trans_le xy)]
  gcongr

lemma CurveLaw.slope (h : d.CurveLaw P) (hx : 0 < x) (xy : x ≤ y) (hy : y ≤ 2*R) :
    P y - P x ≤ (y-x) * d.slope R := by
  obtain ⟨c,hc,hc',n,hn,k⟩ := h
  have pos := hx.trans_le xy
  rw [k _ hx, k _ pos, ← mul_sub]
  have g := abs_pow_sub_pow_le y x n
  rw [abs_of_pos pos,abs_of_pos hx,abs_of_nonneg (sub_nonneg.mpr xy),max_eq_left xy] at g
  apply (mul_le_mul_of_nonneg_left ((le_abs_self _).trans g) hc).trans
  rw [show c * ((y-x)*n*y^(n-1)) = (y-x)*(n*c*y^(n-1)) by ring]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr xy)
  unfold Dial.slope
  apply le_add_of_nonneg_of_le zero_le_one
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · exact mul_le_mul (by exact_mod_cast hn) (hc'.trans (le_abs_self _)) hc (by positivity)
  · exact (pow_le_pow_left₀ pos.le (hy.trans (le_max_right 1 _)) _).trans
      (pow_le_pow_right₀ (le_max_left ..) (Nat.le_trans (Nat.sub_le ..) hn))

end Dial
end OAI.NumberTheory.Langlands.LatticeModifications.Kiln
