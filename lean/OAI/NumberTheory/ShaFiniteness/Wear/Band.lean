module
public import OAI.NumberTheory.ShaFiniteness.Gauge.Basic
public import OAI.NumberTheory.RankCircuits.Rectangle.Gauges

/-!
# Pascal encoding and bandwidth
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Wear
open Filter OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square

set_option synthInstance.maxSize 4096

open Pas Polynomial

variable {J : ℕ}

section Pascal

variable {R : Type} [CommRing R]

def shift (a : R) : Matrix (Fin J) (Fin J) R :=
  Matrix.of fun i j => a^(i.val-j.val) * i.val.choose j.val

private theorem form (i : Fin J) (x y : R) :
    (x+y)^i.val = ∑ j : Fin J, x^j.val * shift y i j := by
  simp only [add_pow, shift, Matrix.of_apply, ←mul_assoc]
  rw [Fin.sum_univ_eq_sum_range
    (fun j => x^j * y^(i.val-j) * (i.val.choose j : R))]
  refine Finset.sum_subset (Finset.range_mono i.isLt) ?_
  intro j _ h
  rw [Finset.mem_range, not_lt] at h
  simp [Nat.choose_eq_zero_of_lt (show i.val < j from h)]

private theorem form' (i : Fin J) (x : R[X]) (y : R) :
    (x+C y)^i.val = ∑ j : Fin J, x^j.val * C (shift y i j) := by
  rw [form]; simp [shift]

private theorem band (z : R) (i j : Fin J) :
    (shift (J:=J) (-1:R) * Matrix.diagonal (fun i : Fin J => z^i.val) * shift (J:=J) (1:R)) i j =
      z^j.val * shift (z-1) i j := by
  have e : ((X+C 1)*C z + C (-1))^i.val = (X*C z + C (z-1))^i.val := by
    congr 1
    simp
    ring
  rw [form', form'] at e
  simp only [mul_pow, ← map_pow] at e
  have h := congrArg (fun p => p.coeff j.val) e
  simp only [finsetSum_coeff, coeff_mul_C, coeff_X_add_C_pow, coeff_X_pow,
    Fin.val_inj] at h
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  convert h using 1
  · apply Finset.sum_congr rfl
    intro k _
    simp only [shift, Matrix.of_apply]
    ring
  · simp

private theorem shift_zero : shift (J:=J) (0:R) = 1 := by
  ext i j
  rcases lt_trichotomy i j with h|h|h
  · simp [shift,Nat.choose_eq_zero_of_lt h,h.ne]
  · subst i; simp [shift]
  · simp [shift,zero_pow (Nat.sub_pos_of_lt h).ne',h.ne']

private theorem shift_inverse :
    shift (J:=J) (-1:R) * shift 1 = 1 := by
  ext i j
  simpa [shift_zero] using band (1:R) i j

end Pascal

variable {L : Type} (p : Pas.Port L (Fin J))

def E : Matrix L L ℤ := p.infM (shift 1)
def F : Matrix L L ℤ := p.infM (shift (-1))

theorem undo [Fintype L] [DecidableEq L] : F p * E p = 1 := by
  rw [F,E,←p.infM_mul,shift_inverse]
  exact p.vary_one

theorem inverse [Fintype L] [DecidableEq L] : E p * F p = 1 :=
  mul_eq_one_comm.mpr (undo p)

theorem lower (i j : L) (h : E p i j ≠ 0) : (p.get j).val ≤ (p.get i).val := by
  contrapose! h
  simp [E,Port.infM,Port.vary,shift,Nat.choose_eq_zero_of_lt h]

variable {R : Type} [CommRing R]

private theorem cast_shift (a : ℤ) :
    (p.infM (shift a)).map (Int.castRingHom R) = p.infM (shift (a:R)) := by
  ext
  simp only [Port.infM, Port.vary, shift, Matrix.map_apply, Matrix.of_apply]
  split <;> simp

variable [Fintype L] [DecidableEq L]

omit [Fintype L] in
private theorem diag (z : R) :
    Matrix.diagonal (fun i => z ^ (p.get i).val) =
    p.infM (Matrix.diagonal (fun i => z ^ i.val)) :=
  (p.vary_diagonal (fun _ i => z ^ i.val)).symm

theorem order_entry (I : Ideal R) (z : R) (hz : z-1 ∈ I) (i j : L) :
    ((F p).map (Int.castRingHom R) * Matrix.diagonal (fun i => z ^ (p.get i).val) *
      (E p).map (Int.castRingHom R)) i j ∈ I ^ ((p.get i).val - (p.get j).val) := by
  rw [F,E,cast_shift,cast_shift,Int.cast_neg,Int.cast_one, diag p,
    ← p.infM_mul,← p.infM_mul]
  simp only [Port.infM, Port.vary, Matrix.of_apply]
  split
  · rw [band]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hz _))
  · exact Ideal.zero_mem _

theorem order_test (l r : L → Bool) (d : ℕ)
    (h : ∀ i j, l i → r j → d ≤ (p.get i).val - (p.get j).val) :
    UniversalOrder (Matrix.diagonal (fun i => if l i then (1:ℤ) else 0) * F p)
      (E p * Matrix.diagonal (fun i => if r i then (1:ℤ) else 0))
      (fun _ => ()) (fun i => (p.get i).val) d := by
  unfold UniversalOrder
  rw [show Fintype.ofFinite L = ‹Fintype L› from Subsingleton.elim ..]
  rw [show (fun a b : L => Classical.propDecidable (a = b)) = ‹DecidableEq L› from Subsingleton.elim ..]
  intro S inst I ξ hξ i j
  simp only [Matrix.map_mul, zpow_natCast, Units.val_pow_eq_pow_val,
    Matrix.diagonal_map (map_zero (Int.castRingHom S))]
  rw [←mul_assoc,Matrix.mul_diagonal,mul_assoc,mul_assoc,Matrix.diagonal_mul]
  by_cases a : l i = true
  · by_cases b : r j = true
    · rw [ite_eq_left a, ite_eq_left b,map_one,one_mul,mul_one,←mul_assoc]
      exact Ideal.pow_le_pow_right (h i j a b) (order_entry p I _ (hξ ()) i j)
    rw [ite_eq_right b,map_zero,mul_zero]; exact Ideal.zero_mem _
  rw [ite_eq_right a,map_zero,zero_mul,zero_mul]; exact Ideal.zero_mem _

theorem twist {K : Type} [Field K] (z : K) :
    Matrix.diagonal (fun i => z^((p.get i).val:ℤ)) *
      (E p).map (Int.castRingHom K) = p.infM (Gauge.rows z J 0) := by
  simp only [zpow_natCast]
  rw [E, cast_shift, Int.cast_one, diag p, ←p.infM_mul]
  congr 1
  ext
  simp [shift,Gauge.rows]

end OAI.NumberTheory.ShaFiniteness.Wear
