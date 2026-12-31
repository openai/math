module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Archive
public import OAI.NumberTheory.Langlands.PageMatrix.Block
import OAI.NumberTheory.Langlands.VReg

/-!
# Board block operators
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge
open PageMatrix

section

variable {K L I R : Type*} [Ring R] [DecidableEq I]

lemma block_eq [Fintype K] [Fintype L] (i : K ↪ I) (j : L ↪ I) (x : Matrix K L R) :
    block i j x = paste i j x := rfl

lemma paste_idem [Fintype I] [Fintype K] {a : Matrix K K R}
    (i : K ↪ I) (h : IsIdempotentElem a) : IsIdempotentElem (paste i i a) := by
  rw [IsIdempotentElem, paste_mul, h.eq]

lemma paste_single [Fintype K] [DecidableEq K]
    (i : K ↪ I) (k k' : K) (r : R) :
    paste i i (Matrix.single k k' r) = Matrix.single (i k) (i k') r := by
  ext a b
  rw [paste, Matrix.mul_apply]
  rw [Finset.sum_eq_single_of_mem k' (Finset.mem_univ _), Matrix.mul_single_apply_same]
  · simp only [Matrix.single_apply, inc, prj, Matrix.submatrix_apply, id_eq, Matrix.one_apply,
      eq_comm (a := a)]
    by_cases ha : i k = a <;> by_cases hb : i k' = b <;> simp [ha, hb]
  · intro x _ hx
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hx, zero_mul]

lemma paste_mem (S : Subring R) [Fintype K] [Fintype L] (i : K ↪ I) (j : L ↪ I)
    {x : Matrix K L R} (hx : ∀ a b, x a b ∈ S) (a b) : paste i j x a b ∈ S := by
  rw [paste, Matrix.mul_apply]
  refine S.sum_mem (fun k _ => S.mul_mem ?_ ?_)
  · rw [Matrix.mul_apply]
    refine S.sum_mem (fun l _ => S.mul_mem ?_ (hx ..))
    simp only [inc, Matrix.submatrix_apply, Matrix.one_apply]
    split <;> simp
  · simp only [prj, Matrix.submatrix_apply, Matrix.one_apply]
    split <;> simp

lemma diag_mul [Fintype I] (a b : R) :
    diagConst a * diagConst b = (diagConst (a * b) : Matrix I I R) :=
  Matrix.diagonal_mul_diagonal ..

lemma diag_one_sub (a : R) : diagConst (1 - a) = 1 - (diagConst a : Matrix I I R) := by
  simp only [diagConst, ← Matrix.diagonal_one, Matrix.diagonal_sub]

lemma diag_idem [Fintype I] {a : R} (ha : IsIdempotentElem a) :
    IsIdempotentElem (diagConst a : Matrix I I R) := by
  rw [IsIdempotentElem, diag_mul, ha.eq]

end

variable {p : ℕ} [Fact p.Prime]

namespace Blocks
variable (B : Blocks p) (J : ℕ)

@[simp] lemma apart_xy : Apart (B.ix J) (B.iy J) := by simp [Apart, ix, iy]
@[simp] lemma apart_yx : Apart (B.iy J) (B.ix J) := (B.apart_xy J).symm
@[simp] lemma apart_xu : Apart (B.ix J) (B.iu J) := by simp [Apart, ix, iu]
@[simp] lemma apart_ux : Apart (B.iu J) (B.ix J) := (B.apart_xu J).symm
@[simp] lemma apart_xz : Apart (B.ix J) (B.iz J) := by simp [Apart, ix, iz]
@[simp] lemma apart_zx : Apart (B.iz J) (B.ix J) := (B.apart_xz J).symm
@[simp] lemma apart_yu : Apart (B.iy J) (B.iu J) := by simp [Apart, iy, iu]
@[simp] lemma apart_uy : Apart (B.iu J) (B.iy J) := (B.apart_yu J).symm
@[simp] lemma apart_yz : Apart (B.iy J) (B.iz J) := by simp [Apart, iy, iz]
@[simp] lemma apart_zy : Apart (B.iz J) (B.iy J) := (B.apart_yz J).symm
@[simp] lemma apart_uz : Apart (B.iu J) (B.iz J) := by simp [Apart, iu, iz]
@[simp] lemma apart_zu : Apart (B.iz J) (B.iu J) := (B.apart_uz J).symm
@[simp] lemma apart_sn : Apart B.someU B.noneU := fun _ _ => Option.some_ne_none _
@[simp] lemma apart_ns : Apart B.noneU B.someU := B.apart_sn.symm

end Blocks

namespace Board
variable {A : Type} [CommRing A] {B : Blocks p} {J : ℕ} {t : Run} {ρ : Reel}
variable (D : Board A B t J ρ)

/-- Reverse of the chosen prefix map on its source slice. -/
def hook (d) := D.pick d * D.jack d * D.pick d

def back (d) := D.pick d * D.jack d

def yHead := paste (B.iy J) (B.iy J) D.yPref

def yTail := paste (B.iy J) (B.iy J) (1 - D.yPref)

def xTail : B.Sq J D.R := paste (B.ix J) (B.ix J) (diagConst (1 - D.pref t.xBits))

def topOp := D.pad + D.yTail

def spanOp (d) := paste (B.iu J) (B.iu J) (D.liftU d)

lemma pad_paste : D.pad = paste (B.iu J) (B.iu J) 1 := rfl

lemma liftU_eq (d) :
    D.liftU d = paste B.someU B.someU (diagConst (D.back t.yBits)) +
      paste B.noneU B.noneU (diagConst (D.back d)) := rfl

lemma pad_idem : IsIdempotentElem D.pad := paste_idem _ .one

namespace Sound

open Langlands

variable {D} (s : D.Sound)
include s

lemma pref_jack (d) : D.pref d * D.jack d = D.jack d := s.jack_pick d

lemma pref_idem (d) : IsIdempotentElem (D.pref d) := by
  rw [pref, IsIdempotentElem, ← mul_assoc, s.jack_pick]

lemma jack_back (d) : D.jack d * D.back d = D.jack d := by
  rw [back, ← mul_assoc, s.jack_pick]

lemma back_idem (d) : IsIdempotentElem (D.back d) := by
  rw [back, IsIdempotentElem, mul_assoc, ← mul_assoc (D.jack d), s.jack_pick]

lemma back_hook (d) : D.back d * D.hook d = D.hook d := by
  change _ * (D.back d * _) = _
  rw [← mul_assoc, (s.back_idem d).eq]
  rfl

lemma jack_hook (d) : D.jack d * D.hook d = D.pref d := by
  rw [hook, pref, ← mul_assoc, ← mul_assoc, s.jack_pick]

lemma hook_jack (d) : D.hook d * D.jack d = D.back d := by
  change D.back d * _ * _ = _
  rw [mul_assoc]
  exact s.back_idem d

lemma y_idem : IsIdempotentElem D.yPref := by
  unfold IsIdempotentElem
  calc
    _ = D.yPref * (diagConst (D.pref t.yBits) * D.yPref) := by rw [s.pref_y]
    _ = _ := by rw [← mul_assoc, s.y_pref, s.pref_y]

lemma y_jack : D.yPref * diagConst (D.jack t.yBits) = diagConst (D.jack t.yBits) := by
  rw [← s.pref_jack t.yBits, ← diag_mul, ← mul_assoc, s.y_pref]

lemma yHead_idem : IsIdempotentElem D.yHead := paste_idem _ s.y_idem

lemma yTail_idem : IsIdempotentElem D.yTail := paste_idem _ s.y_idem.one_sub

lemma xTail_idem : IsIdempotentElem D.xTail :=
  paste_idem _ (diag_idem (s.pref_idem _).one_sub)

lemma liftU_idem (d) : IsIdempotentElem (D.liftU d) :=
  (paste_idem _ (diag_idem (s.back_idem _))).add_of_orth
    (paste_idem _ (diag_idem (s.back_idem _)))
    (B.apart_sn.paste_mul ..) (B.apart_ns.paste_mul ..)

lemma topOp_idem : IsIdempotentElem D.topOp :=
  D.pad_idem.add_of_orth s.yTail_idem
    ((B.apart_uy J).paste_mul ..) ((B.apart_yu J).paste_mul ..)

lemma spanOp_idem (d) : IsIdempotentElem (D.spanOp d) := paste_idem _ (s.liftU_idem d)

lemma pref_mem (d) : D.pref d ∈ D.plain :=
  D.plain.mul_mem (s.eval_mem _) (s.pick_mem _)

open Filter

lemma pref_jack_of_le (d f : t.Bits) (h : ∀ᶠ n in t.u.f, d.count n ≤ f.count n) :
    D.pref f * D.jack d = D.jack d := by
  have e : D.jack d = D.jack f * D.eval
      (fun n _ => (p : A) ^ (f.count n - d.count n)) := by
    rw [jack, jack, ← map_mul]
    apply s.eval_congr
    filter_upwards [h] with n hn
    funext m
    simp only [Pi.mul_apply, ← pow_add]
    congr 1
    have := f.le n
    omega
  rw [e, ← mul_assoc, s.pref_jack]

end Sound
end Board

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge
