module

public import OAI.NumberTheory.ShaFiniteness.Op.Port

/-!
# Coefficients and inverses on spectator factors
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits NSA Pas Classical

namespace OAI.NumberTheory.ShaFiniteness.Op

variable {S A B : Obj.{0}} {K G : Type} [Field K]

lemma coeff_inflate (x : HP S A) (M : Op A K G) (i j : S) (g : Hy G) :
    (inflate x M).coeff i j g =
      if hpPut x i (x j) = j then M.coeff (x i) (x j) g else 0 := by
  split_ifs with h <;> standardize with h <;> simp [Port.infM, Port.vary, Port.Fiber, h]

variable {x : HP S A} {y : HP S B} {M : Op A K G} {i j : S} {g : Hy G}

lemma coeff_ne_of_inflate (h : (inflate x M).coeff i j g ≠ 0) :
    M.coeff (x i) (x j) g ≠ 0 := by
  rw [coeff_inflate] at h
  split at h
  · exact h
  · exact (h rfl).elim

lemma diag_inflate (ho : hpOrth y x) (h : (inflate x M).coeff i j g ≠ 0) :
    y i = y j := by
  rw [coeff_inflate] at h
  split at h
  next he =>
    standardize with ho he
    exact (ho.other.fiber he).symm
  exact (h rfl).elim

lemma _root_.OAI.NumberTheory.ShaFiniteness.map_inverse {R T : Type*} [MonoidWithZero R] [MonoidWithZero T]
    {F : Type*} [FunLike F R T] [MonoidHomClass F R T] (f : F) {r : R} (h : IsUnit r) :
    f (Ring.inverse r) = Ring.inverse (f r) := by
  apply (h.map f).mul_left_cancel
  rw [← map_mul, Ring.mul_inverse_cancel _ h, map_one, Ring.mul_inverse_cancel _ (h.map f)]

lemma inflate_inverse [HIdx S] [HIdx A] [Group G] (x : HP S A) (h : IsUnit M) :
    inflate x (Ring.inverse M) = Ring.inverse (inflate x M) := map_inverse (inflateHom x) h

end OAI.NumberTheory.ShaFiniteness.Op
