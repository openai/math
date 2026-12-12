module

public import OAI.NumberTheory.Transcendence.MixedTate.Obstruction.ShapeStatement
public import OAI.NumberTheory.Transcendence.MixedTate.Obstruction.EngineSpec
public import OAI.NumberTheory.Transcendence.PadicLogarithms.Obs.Geometry

/-!
# Opposite traversals

In the standard rail geometry space stations on every second rail
marker; thus the common midpoint is itself a marker.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Obstruction.Shape

open Engine Real Tensor PadicLogarithms.Obs
open Format

namespace Form

variable (t : Form)

lemma logm : 0 ≤ logb 2 t.m :=
  logb_nonneg (by norm_num) (by exact_mod_cast t.m_pos)

lemma logr : 0 ≤ logb 2 t.r :=
  logb_nonneg (by norm_num) (by exact_mod_cast t.r_pos)

lemma logd : 0 ≤ logb 2 t.d :=
  logb_nonneg (by norm_num) (by exact_mod_cast t.d_pos)

lemma k_le : 4 * (t.k : ℝ) ≤ t.U := by
  linarith [t.bound, t.logm, t.logr, t.logd]

lemma len_bounds :
    t.u / 4 ≤ ((t.U / 2 - 1 : ℕ) : ℝ) ∧
    0 < t.U / 2 - 1 ∧
    ((t.U / 2 - 1 : ℕ) : ℝ) + 1 ≤ t.u / 2 := by
  have : 10^8 ≤ t.U := by exact_mod_cast t.big
  unfold u
  rw [div_le_iff₀ (by norm_num), le_div_iff₀ (by norm_num)]
  norm_cast
  omega

def fmt : Format where
  U := t.U
  n := t.U / 2 - 1
  d := 2
  stations := t.len_bounds.2.1
  data := by decide
  size := by simpa using t.len_bounds.2.2

lemma n_lo : (t.U : ℝ) / 4 ≤ t.fmt.n := t.len_bounds.1

lemma fmt_big : t.fmt.Big :=
  ⟨(by norm_num : (10:ℝ)^6 ≤ 10^8).trans t.big⟩

lemma slots : 2 * t.k ≤ t.fmt.n + 1 := by
  have : 4 * t.k ≤ t.U := by exact_mod_cast t.k_le
  simp only [fmt]
  omega

def double (j : Fin t.k) : Fin t.fmt.n :=
  ⟨2 * j.val, by have := t.slots; omega⟩

lemma mono : StrictMono t.double := fun _ _ h =>
  Fin.mk_lt_mk.mpr (Nat.mul_lt_mul_of_pos_left h (by decide))

def mid : Fin t.fmt.n :=
  ⟨t.k - 1, by have := t.slots; have := t.k_pos; omega⟩

lemma horizontal (i j : Fin t.fmt.n) :
    dist (t.fmt.station i) (t.fmt.station j) =
      |t.fmt.x i.succ - t.fmt.x j.succ| := by
  simp [station, rail, dist_pt, sqrt_sq_eq_abs]

lemma diameter (i j : Fin t.fmt.n) :
    dist (t.fmt.station i) (t.fmt.station j) ≤ 1 := by
  rw [horizontal, abs_le]
  constructor
  · linarith [t.fmt.x_lower i.succ, t.fmt.x_le j.succ]
  · linarith [t.fmt.x_lower j.succ, t.fmt.x_le i.succ]

def site (sg : Bool) (j : Fin t.k) :=
  t.fmt.station (t.double (visit sg j))

lemma center (sg : Bool) (j : Fin t.k) :
    dist (t.site sg j) (t.fmt.station t.mid) =
      dist (t.site false j) (t.site true j) / 2 := by
  have sum :
      t.fmt.x (t.double j).succ + t.fmt.x (t.double j.rev).succ =
        2 * t.fmt.x t.mid.succ := by
    simp only [x, double, mid, Fin.val_succ, Fin.val_rev]
    push_cast [Nat.cast_sub j.isLt, Nat.cast_sub t.k_pos]
    ring
  simp only [site, horizontal, visit, Bool.false_eq_true, ↓reduceIte]
  split
  · rw [abs_sub_comm _ (t.fmt.x t.mid.succ)]
    rw [show t.fmt.x t.mid.succ - _ =
        (t.fmt.x (t.double j).succ - t.fmt.x (t.double j.rev).succ) / 2 by linarith,
      abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  · rw [show _ - t.fmt.x t.mid.succ =
        (t.fmt.x (t.double j).succ - t.fmt.x (t.double j.rev).succ) / 2 by linarith,
      abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]

lemma tri : perim3 src dst (t.fmt.station t.mid) ≤ 10 := by
  have left : dist src (t.fmt.station t.mid) ≤ 2 :=
    (t.fmt.src_rail t.mid.succ).trans (by linarith [t.fmt.x_le t.mid.succ, t.fmt.gap_le])
  rw [perim3]
  linarith [dist_triangle dst src (t.fmt.station t.mid), dist_comm src dst,
    dist_comm src (t.fmt.station t.mid), dist_src_dst]

instance : NeZero t.m := ⟨t.m_pos.ne'⟩

lemma bits_m : bits (Fin t.m) ≤ t.U / (4:ℝ) := by
  rw [bits, Nat.card_fin]
  linarith [t.bound, t.logd, t.logr]

lemma bits_pair : logb 2 t.r + logb 2 t.d ≤ t.U / (4:ℝ) := by
  linarith [t.bound, t.logm]

def scene : Scene where
  U := t.U
  E := Fin t.m
  k := t.k
  r := t.r
  d := t.d
  a := src
  b := dst
  y := t.fmt.station t.mid
  u := t.site
  sites := t.fmt.sites
  big := t.big
  r_pos := t.r_pos
  d_pos := t.d_pos
  k_le := by linarith [t.k_le]
  bits_le := by linarith [t.bits_m]
  r_le := by linarith [t.bits_pair, t.logd]
  d_le := by linarith [t.bits_pair, t.logr]
  ha := Or.inl rfl
  hb := Or.inr (Or.inl rfl)
  hy := Or.inr (Or.inr ⟨_,rfl⟩)
  hu _ _ := Or.inr (Or.inr ⟨_,rfl⟩)
  width := t.fmt.width
  tri := t.tri
  dst := by rw [dist_src_dst]; norm_num
  mid := t.center
  diam j := (t.diameter ..).trans (by norm_num)

lemma coupon :
    (logb 2 t.r + logb 2 t.d) + (logb 2 t.r - 10) * t.fmt.gap ≤
      t.scene.target - 1 / t.scene.N ^ 11 := by
  change _ ≤ (perim3 src dst (t.fmt.station t.mid) * logb 2 t.r +
    dist src dst * logb 2 t.d) - t.fmt.tol
  rw [dist_src_dst]
  have ru : logb 2 t.r ≤ t.fmt.u := t.scene.r_le
  linarith only [mul_le_mul_of_nonneg_right (t.fmt.perim_station t.mid) t.logr,
    t.fmt.u_mul_tol, mul_le_mul_of_nonneg_right ru t.fmt.tol_pos.le,
    t.fmt.tol_le_gap, t.fmt.gap_pos]

end Form

end OAI.NumberTheory.Transcendence.MixedTate.Obstruction.Shape
