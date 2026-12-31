module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Dive.Stake
public import OAI.NumberTheory.Langlands.PortPiece
public import OAI.NumberTheory.Langlands.FinLaw.Map
import OAI.NumberTheory.Langlands.EN.FinitePiece
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Phase

/-!
# Phase shifts for the sweep

After hiding the word by the column shift, predicted phase
differences on each orbit, except at wraps.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Dive
open ArithmeticGeometry.Langlands.Pack Real

abbrev Base (a : Pad ℝ) [NeZero a.radix] (r n : ℕ) [NeZero n] :=
  (words a).prod (torus r n)

variable {a : Pad ℝ} [NeZero a.radix] {r n : ℕ} [NeZero n]

def key (a : Pad ℝ) [NeZero a.radix] (n : ℕ) [NeZero n] (v : Fin r → ℝ) :
    Port (torus r n) (Base a r n) where
  get z := (z.2 : Fin r → ZMod n) - col n v (a.shift z.1)
  put z y := (z.1,(y : Fin r → ZMod n) + col n v (a.shift z.1))
  get_put := by simp
  put_get := by simp
  put_put _ _ _ := rfl

variable {C : Alphabet} (p : Port (Base a r n) C)

def hide (v : Fin r → ℝ) : Port (words a) C :=
  (Stage.hide _ n v a.shift).trans p

def latch (v : Fin r → ℝ) := (key a n v).trans p

def phase (w : Fin r → ℝ) (t : Fin a.digits → ℝ) (z : C)
    (j : Fin a.digits) : UnitAddCircle :=
  ((t j * (w ⬝ᵥ atPoint (p.get z).2) : ℝ) : UnitAddCircle)

lemma locked (v : Fin r → ℝ) (x y : C) (h : (hide p v).Orbit x y) :
    (latch p v).get x = (latch p v).get y := by
  conv_rhs => rw [← h]
  simp [latch, key, hide, Stage.hide]

lemma latch_get (v : Fin r → ℝ) (z : C) :
    (p.get z).2 = ((latch p v).get z : Fin r → ZMod n) +
      col n v (a.shift ((hide p v).get z)) := by
  simp [latch,key,hide,Stage.hide]

def load (a : Pad ℝ) := a.margin / 32

structure Safe (a : Pad ℝ) (r n : ℕ) : Prop extends a.Valid where
  start : 1 ≤ load a
  budget : r ≤ exp (load a)
  depth_grid : a.depth ≤ log n

namespace Safe

private def delta (a : Pad ℝ) := 2 * exp (-31 * load a)

variable (s : Safe a r n)
include s

omit [NeZero a.radix] in
private lemma small : 1 / (n:ℝ) ≤ exp (-a.depth) := by
  rw [← exp_log (by exact_mod_cast NeZero.pos n : 0 < (n:ℝ)), one_div, ← exp_neg]
  exact exp_le_exp.mpr (neg_le_neg s.depth_grid)

omit [NeZero a.radix] in
private lemma tiny : 1/(n:ℝ) ≤ exp (-31 * load a) :=
  s.small.trans (exp_le_exp.mpr (by
    dsimp [load]; linarith [s.depth, s.margin, size_pos s.toValid]))

omit [NeZero a.radix] in
private lemma wraps (l : Port (torus r n) C) :
    (FinLaw.unif C).prob {z | ¬ Parcel.Interior (delta a) (l.get z)} ≤ exp (-a.margin/2) := by
  change (FinLaw.unif C).prob (l.get ⁻¹' {y | ¬ Parcel.Interior (delta a) y}) ≤ _
  rw [← FinLaw.prob_map, ← show (l.piece : C → torus r n) = l.get from
        funext l.piece_apply, l.piece.map_unif,
      FinLaw.prob_unif, div_le_iff₀ (by exact_mod_cast Nat.card_pos)]
  refine (Parcel.card_outer_le (by unfold delta; positivity : 0 ≤ delta a)).trans
    (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  refine (mul_le_mul s.budget (d := 7 * exp (-31 * load a)) ?_
    (by unfold delta; positivity) (exp_pos _).le).trans ?_
  · unfold delta; have := s.tiny; rw [div_eq_mul_inv] at this ⊢; linarith
  · rw [mul_left_comm, ←exp_add]
    apply le_trans (mul_le_mul_of_nonneg_right
      (show 7 ≤ exp 6 by linarith [add_one_le_exp 6]) (exp_pos _).le)
    rw [←exp_add,exp_le_exp]
    have := s.start; dsimp [load] at *; linarith

variable {v w : Fin r → ℝ} {scalar : ℝ}
  (hv : ∀ j, |v j| ≤ exp (load a)) (hw : ∀ j, |w j| ≤ exp (load a))
  (hd : |w ⬝ᵥ v - scalar| ≤ exp (2*load a - a.depth))

include hv hw hd

private lemma single (z : C) (good : Parcel.Interior (delta a) ((latch p v).get z)) :
    |w ⬝ᵥ atPoint (p.get z).2 - w ⬝ᵥ atPoint ((latch p v).get z) -
      scalar * a.shift ((hide p v).get z)| ≤ 2 * exp (2*load a - a.depth) := by
  let u := a.shift ((hide p v).get z)
  let y : Fin r → ZMod n := (latch p v).get z
  have hu : |u| ≤ exp (-a.margin) := s.shift _
  have sm (j) : |v j * u| + 1/n ≤ delta a := by
    rw [abs_mul, delta, two_mul]
    refine add_le_add ((mul_le_mul (hv _) hu (abs_nonneg _) (exp_pos _).le).trans_eq ?_) s.tiny
    rw [←exp_add]
    congr 1; unfold load; ring
  rw [latch_get p v z, two_mul]
  refine (abs_sub_le _ ((w ⬝ᵥ v) * u) _).trans (add_le_add ?_ ?_)
  · refine (Parcel.col_dot_err good w v (atPoint y) u _ 0 sm hw
      (by intro; simp [y])).trans ?_
    rw [add_zero]
    calc
      _ ≤ exp (load a) * (exp (load a) * exp (-a.depth)) := by
        gcongr
        · exact s.budget
        · exact s.small
      _ = _ := by rw [←exp_add,←exp_add]; congr 1; ring
  · change |w ⬝ᵥ v * u - scalar * u| ≤ _
    rw [←sub_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      (hu.trans (exp_le_one_iff.mpr (neg_nonpos.mpr s.margin.le)))).trans hd

lemma predicts {t : Fin a.digits → ℝ} (ht : a.permits t) :
    ∃ bad : Set C, (FinLaw.unif C).prob bad ≤ exp (-a.margin/2) ∧
      ∀ x y, x ∉ bad → y ∉ bad → (hide p v).Orbit x y → ∀ j,
        dist (phase p w t x j - phase p w t y j)
          ((t j * (scalar * (a.shift ((hide p v).get x) -
              a.shift ((hide p v).get y))) : ℝ) : UnitAddCircle) ≤
            exp (-(2*a.g+a.margin/2)) := by
  refine ⟨_,s.wraps (latch p v),fun x y gx gy o j => ?_⟩
  have hx := single p s hv hw hd x (not_not.mp gx)
  have hy := single p s hv hw hd y (not_not.mp gy)
  rw [locked p v x y o] at hx
  rw [phase,phase,← AddCircle.coe_sub]
  apply (Parcel.dist_view ..).trans
  rw [← mul_sub, ← mul_sub, abs_mul]
  refine (mul_le_mul (show |t j| ≤ _ from ht j)
    (d := 4 * exp (2*load a-a.depth)) ?_ (abs_nonneg _) (exp_pos _).le).trans ?_
  · exact abs_le.mpr ⟨by linarith [abs_le.mp hx,abs_le.mp hy],
      by linarith [abs_le.mp hx,abs_le.mp hy]⟩
  · rw [mul_left_comm, ← exp_add]
    apply le_trans (mul_le_mul_of_nonneg_right
      (show 4 ≤ exp 3 by linarith [add_one_le_exp 3]) (exp_pos _).le)
    rw [←exp_add,exp_le_exp]
    have := s.start; dsimp [load] at *
    linarith only [this, s.depth, digit_le s.toValid]

end Safe
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Dive
