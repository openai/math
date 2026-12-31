module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Sound
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowSpTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.WindowEvalSize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Chamber
import OAI.NumberTheory.Langlands.RawPP.Length.LengthVal
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Validating probes
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf

open ArithmeticIntersections OrderDual Arith Arith.Place

variable {R : Arith} {K : Sky} {S : Static}
  {k : Seat R K} {F : Surface K S} {X : Shape K} {v : R.Place} {d : ℝ}

private theorem emitter (A : R.Bundle) (x : A.Cutᵒᵈ) :
    rk x = A.rank - rk x.ofDual := by
  change rk (toDual x.ofDual) = _
  rw [rk_toDual, Ranked.dualOffset_eq, Sb.rk_top, Sb.rk_bot, zero_add]
  rfl

private theorem box_len (e : v.Eval) (a b : ℝ) (A : R.Bundle) :
    e.len (v.reduce a b A.obj) = width a b * A.rank := by
  have h : R.rk A.obj = A.rank := R.rank_iso A.iso
  rw [e.len_reduce, h]

private theorem dual {L : Type*} [Lattice L] [OrderTop L] (f : L → ℝ)
    (hm : Monotone f) (ha : ∀ x y, f (x ⊔ y) + f (x ⊓ y) = f x + f y)
    (r : ℝ) (h : f ⊤ ≤ r) : IsMass (fun x : Lᵒᵈ => r - f x.ofDual) where
  nn _ := sub_nonneg.mpr ((hm le_top).trans h)
  mono _ _ e := sub_le_sub_left (hm e) _
  add x y := by
    simp only [ofDual_sup, ofDual_inf]
    linear_combination -ha x.ofDual y.ofDual

variable [v.canSpec.Good]

private theorem calibrated [EvalRank] (P : Probe k F X v d) : P.Calibrated where
  val {A} e := by
    let B := P.space A
    refine dual (L := (v.redPP (-d) 0).pred B.inB) (fun w => e.redLen (-d) 0 w)
      (fun _ _ h => e.redLen_mono _ _ h) (e.redLen (-d) 0).sup_add_inf
      (e.len (v.reduce (-d) 0 B.obj)) ?_
    rw [box_len, e.redLen_top]
    exact le_refl _
  len {A} e x := by
    rw [emitter]
    unfold Probe.mass Probe.spot
    rw [ofDual_toDual, e.len_sp, box_len]
    have hw : width (-d) 0 = d := by simp [width, P.width]
    rw [hw, ← mul_sub]
    rfl

private theorem overlap (e : v.Eval) (A B : R.Bundle) (hb : B.rank = 1)
    (x y : A.Cut) :
    e.overlap v.canSpec d (A.tensor B)
      ((tRight B.gen).sub x) ((tRight B.gen).sub y) =
    e.overlap v.canSpec d A x y := by
  have h : (A.tensor B).rank = A.rank * B.rank := R.rank_tensor ..
  unfold Eval.overlap
  rw [← x.tensor_top, ← y.tensor_top,
    v.canSpec.sp_lft, v.canSpec.sp_lft, ← v.lft_sup, e.len_lft,
    box_len, box_len, h, hb, one_mul, mul_one]

public theorem audited [EvalRank] (R : Arith) : Audited R := by
  intro K S k F X v _ d P
  exact
    { calibrated P with
      patch := fun p q A e => by
        change e.overlap _ _ _ (P.read (p.cut (⊤ : (F.slot X).Cut A))).ofDual _ = _
        rw [P.read_patch, P.read_patch]
        exact overlap e _ (P.pad A) (P.a.r.rank_tile A) _ _ }

end OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf
