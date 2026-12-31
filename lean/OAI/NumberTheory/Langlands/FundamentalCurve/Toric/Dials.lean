module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Screen
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Paid
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Frame
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Monomial masks and rotations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open OC Filter AddMonoidAlgebra
open scoped Ac

variable {R S : Type} [CommRing R] [CommRing S]

def headM (s : Scale) (a t : ℝ) : Mat (line s a) (line s a) R :=
  fun i => Matrix.diagonal (fun j => if j.val < wid s i t then 1 else 0)

def rotM (s : Scale) (a : ℝ) (z : R) : Mat (line s a) (line s a) R :=
  fun _ => Matrix.diagonal (fun j => z ^ j.val)

variable {s : Scale} {a b t : ℝ}

lemma headM_map (σ : R →+* S) :
    Mat.map (headM s a t) σ = headM s a t := by
  apply Mat.ext
  simp [Mat.map, headM, Matrix.diagonal_apply, apply_ite σ]

lemma rotM_map (σ : R →+* S) (z : R) :
    Mat.map (rotM s a z) σ = rotM s a (σ z) := by
  apply Mat.ext
  simp [Mat.map, rotM, Matrix.diagonal_apply, apply_ite σ]

lemma headM_idem :
    Mat.seq (headM s a t) (headM s a t) = headM (R := R) s a t := by
  funext i
  simp only [Mat.seq, headM, Matrix.diagonal_mul_diagonal, ite_mul, one_mul, zero_mul]
  congr 1
  funext j
  split <;> simp

lemma rotM_mul (z z' : R) :
    Mat.seq (rotM s a z) (rotM s a z') = rotM s a (z * z') := by
  funext i
  simp only [Mat.seq, rotM, Matrix.diagonal_mul_diagonal, mul_pow]
  simp [mul_comm]

lemma rotM_one :
    rotM (R := R) s a 1 = Mat.id _ := by
  funext i
  simp [rotM, Mat.id_apply]

lemma head_fst :
    ∀ᶠ i in s.U, Mat.seq (headM s a t)
      (linM (R := R) s a (a - max t 0) (1, 0) (max t 0)) i = 0 := by
  filter_upwards [wid_sub s a (le_max_right t 0)] with i he
  rw [wid_max_zero] at he
  ext j k
  rw [Mat.seq_apply, headM, Matrix.mul_diagonal]
  change (short _ _ (lin ((1 : R), 0) ^ wid s i (max t 0)) _ _) * _ = 0
  rw [wid_max_zero, show lin ((1 : R), 0) ^ wid s i t = single (0, wid s i t) 1 by
    simp [lin_eq, single_pow], short_single (by simpa [wt_apply] using he)]
  simp
  omega

lemma head_last {r : ℝ} (hr : r = max (a - t) 0) :
    ∀ᶠ i in s.U, Mat.seq (headM s a t) (linM (R := R) s a (a - r) (0, 1) r) i =
      linM s a (a - r) (0, 1) r i := by
  filter_upwards [wid_sub s a (show 0 ≤ r by rw [hr]; exact le_max_right _ _),
    wid_le s (show a - r ≤ t by rw [hr]; grind)] with i he hw
  ext j k
  rw [Mat.seq_apply, headM, Matrix.mul_diagonal]
  change (short _ _ (lin ((0 : R), 1) ^ wid s i r) _ _) * _ =
    short _ _ (lin _ ^ _) _ _
  rw [show lin ((0 : R), 1) ^ wid s i r = single (wid s i r, 0) ((-1) ^ wid s i r) by
    simp [lin_eq, ← single_neg, single_pow],
    short_single (by simpa [wt_apply] using he)]
  have h : j.val < wid s i t := (Fin.isLt j).trans_le hw
  simp only [add_zero]
  split
  · rename_i e
    rw [← e, ite_eq_left h, mul_one]
  · exact zero_mul _

lemma rot_lin (z : R) (p : R × R) (ht : 0 ≤ t) (he : a - t = b) :
    ∀ᶠ i in s.U, Mat.seq (rotM s a z) (linM s a b p t) i =
      Mat.seq (linM s a b (z * p.1, p.2) t) (rotM s b z) i := by
  subst b
  filter_upwards [wid_sub s a ht] with i hi
  rw [Mat.seq_apply, Mat.seq_apply, rotM, rotM, ← frameM_dilate, ← frameM_dilate]
  simpa [detB] using! frameM_lin (1, 0) (0, z) p hi

lemma irr_origin : irr ((1 : R), 0) = ⊤ := by simp [irr]
lemma irr_inf : irr ((0 : R), 1) = ⊤ := by simp [irr]


section
variable {K : Type} [Field K] [NumberField K]

lemma paid_head : Paid (headM (R := K) s a t) 0 := by
  apply paid_one rfl
  intro v i j k
  simp only [headM, Matrix.diagonal_apply]
  split_ifs <;> simp

lemma paid_rot {z : K} (h : ∀ v : Place K, v.abv z = 1) :
    Paid (rotM s a z) 0 := by
  apply paid_one rfl
  intro v i j k
  simp only [rotM, Matrix.diagonal_apply]
  split
  · simp [h]
  · simp

end

namespace Screen

variable {C : Ac} [Abel C] (P : Screen s R C)

lemma head_spaces (ho : P.ok (headM s a t)) :
    (P.mp (bin s a) (bin s a) (headM s a t)).range = P.jet a (1, 0) t ∧
      (P.mp (bin s a) (bin s a) (headM s a t)).ker = P.jet a (0, 1) (a - t) := by
  let f := P.mp (bin s a) (bin s a) (headM s a t)
  have h₁ : f.range ≤ P.jet a (1, 0) t := by
    rw [← Mor.push_top, Mor.push_le_iff, jet, ← Mor.ker_seq]
    unfold f chop
    rw [P.comp_zero (bin s a) (bin s a) (bin s (a - max t 0)) ho (P.okLin ..) head_fst, Mor.ker_zero]
  have h₂ : f.ker ≤ P.jet a (0, 1) (a - t) :=
    P.ker_factor _ _ _ ho (P.okLin ..) ((head_last rfl).mono fun _ h => h.symm)
  have m := (P.strictly (bin s a)).monotone
  refine And.imp (P.eq_of_le h₁) (P.eq_of_le h₂)
    ((add_eq_add_iff_eq_and_eq (m h₁) (m h₂)).mp ?_)
  rw [P.len_range_ker, P.len_jet _ irr_origin, P.len_jet _ irr_inf, line_rank, ← mul_add]
  congr 1
  grind

lemma jet_le_of_det {p q : R × R} (hp : irr p = ⊤) (he : detB p q = 0) :
    P.jet a p t ≤ P.jet a q t := by
  apply (P.jet_test ..).mpr
  have h := (P.jet_test (P.jet a p t) p t).mp le_rfl
  filter_upwards [h] with i hi
  exact Near.from_contact (m := 1) hi hp (by rw [pow_one, he, map_zero]; exact Ideal.zero_mem _)
    le_rfl

lemma rot_jet {z : R} (ho : ∀ a, P.ok (rotM s a z))
    {p q : R × R} (hp : irr p = ⊤) (he : detB p (z * q.1, q.2) = 0) :
    (P.mp (bin s a) (bin s a) (rotM s a z)).push (P.jet a p t) ≤ P.jet a q t := by
  rw [Mor.push_le_iff]
  apply (P.jet_le_of_det hp he).trans
  let A := bin s a
  let B := bin s (a - max t 0)
  rw [jet, jet, ← Mor.ker_seq]
  unfold chop
  rw [← P.seq A A B (ho _) (P.okLin ..)]
  exact P.ker_factor A B B (P.okLin ..) (ho _) (rot_lin z q (le_max_right t 0) rfl)

end Screen

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
