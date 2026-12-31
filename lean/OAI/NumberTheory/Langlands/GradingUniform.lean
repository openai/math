module

public import OAI.NumberTheory.Langlands.GradingBasic
public import OAI.NumberTheory.Langlands.Shares
public import OAI.NumberTheory.Langlands.RankMono.RankMono
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Uniform subdivisions

Exact subdivisions with equally weighted layers.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

theorem Shares.avg_uniform (n : ℕ+) (f : Fin n → ℝ) :
    (uniform n).avg f = ((n : ℕ) : ℝ)⁻¹ * ∑ i, f i := by
  rw [Finset.mul_sum]
  rfl

/-- Exact width ratio. -/
def WidthEq (w v : PosReal) (n : ℕ+) : Prop := w.val = (n : ℕ) * v.val

variable {w v u : PosReal} {n m : ℕ+}

namespace WidthEq

theorem refl (w : PosReal) : WidthEq w w 1 := by simp [WidthEq]

theorem comp (h : WidthEq w v n) (h' : WidthEq v u m) :
    WidthEq w u (n * m) := by
  unfold WidthEq at *
  rw [h, h', PNat.mul_coe, Nat.cast_mul, mul_assoc]

theorem fits (h : WidthEq w v n) (i : Fin n) :
    Fits w ((i : ℕ) * v.val) v := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) v.property.le, ?_⟩
  unfold WidthEq at h
  rw [h, ← add_one_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt) v.property.le

end WidthEq

namespace GradeSys

variable (S : GradeSys)

/-- Raw grading into uniform layers (laws apply in case of exact width ratio). -/
def uGrade (v : PosReal) (n : ℕ+) (x : S.win w) : (Shares.uniform n).Power (S.win v) :=
  (Shares.uniform n).vec fun i : Fin n => S.layer ((i : ℕ) * v.val) v x

theorem val_uGrade (x : S.win w) (v : PosReal) (n : ℕ+) (i : Fin n) :
    (S.uGrade v n x i).val = S.layer ((i : ℕ) * v.val) v x := rfl

theorem rk_uGrade (h : WidthEq w v n) (x : S.win w) :
    rk (S.uGrade v n x) = rk x := by
  let f (k : ℕ) := S.cum x (k * v.val)
  have he (i : Fin n) :
      v.val * rk (S.uGrade v n x i).val = f (i + 1 : ℕ) - f i := by
    rw [val_uGrade, S.len_layer_eq (h.fits i)]
    simp only [f, Nat.cast_add, Nat.cast_one, add_one_mul]
  have hn : 0 < ((n : ℕ) : ℝ) := Nat.cast_pos.mpr n.pos
  unfold WidthEq at h
  apply mul_left_cancel₀ w.property.ne'
  rw [Shares.rk_power, Shares.avg_uniform]
  conv_lhs =>
    rw [h, mul_comm _ v.val, mul_assoc, mul_inv_cancel_left₀ hn.ne', Finset.mul_sum]
  simp only [he]
  rw [Fin.sum_univ_eq_sum_range (fun k => f (k + 1) - f k), Finset.sum_range_sub]
  simp [f, ← h]

/-- Uniform grading is monotone and rank preserving. -/
def uGradeMono (h : WidthEq w v n) :
    RankMono (S.win w) ((Shares.uniform n).Power (S.win v)) where
  toFun := S.uGrade v n
  monotone _ _ hx i := S.layer_mono (h.fits i) hx
  map_top := funext fun i => Weight.ext (S.layer_top (h.fits i))
  map_bot := funext fun i => Weight.ext (S.layer_bot (h.fits i))
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply x := by rw [one_mul, S.rk_uGrade h]

@[simp] theorem uGradeMono_apply (h : WidthEq w v n) (x : S.win w) :
    S.uGradeMono h x = S.uGrade v n x := rfl

@[simp] theorem uGradeMono_scale (h : WidthEq w v n) :
    (S.uGradeMono h).scale = 1 := rfl

theorem uGrade_anti (h : WidthEq w v n) (x : S.win w) :
    Antitone (fun i : Fin n => (S.uGrade v n x i).val) :=
  fun i j hij => S.layer_anti (h.fits i) (h.fits j)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) v.property.le) x

@[simp] theorem val_uGrade_one (x : S.win w) (i : Fin 1) :
    (S.uGrade w 1 x i).val = x := by
  erw [val_uGrade, Fin.val_eq_zero, Nat.cast_zero, zero_mul, layer_refl]

theorem uGrade_comp (h : WidthEq w v n) (h' : WidthEq v u m) (x : S.win w)
    (i : Fin n) (j : Fin m) :
    (S.uGrade u (n * m) x (finProdFinEquiv (i, j))).val =
      (S.uGrade u m (S.uGrade v n x i).val j).val := by
  erw [val_uGrade, val_uGrade, val_uGrade, S.layer_layer (h.fits i) (h'.fits j)]
  congr 1
  change (((j : ℕ) + (m : ℕ) * (i : ℕ) : ℕ) : ℝ) * _ = _
  unfold WidthEq at h'
  rw [Nat.cast_add, Nat.cast_mul, h']
  ring

end GradeSys

end OAI.NumberTheory.Langlands
