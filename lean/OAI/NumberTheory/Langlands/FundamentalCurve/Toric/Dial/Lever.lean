module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.DialGuard
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Spell
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.Clean

/-!
# Lever and pitching calculus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith Link
open scoped Ac Reg

variable {R : Arith} [NeutralTensor R] {T : Press R}
variable {G : Type} [CommGroup G]
variable {U V A B C D : Type} {W X Y Z : Reg R}

namespace Dial
variable (d : Dial T G U W) (p : Leaf T A X) (q : Leaf T B Y)
variable (t : A → G) (s : B → G)

lemma lever_one : d.lever p (fun _ => 1) = refl _ := by
  unfold lever
  spell (p ⊗ₚ d.leaf)
  intro z
  rw [keying_apply, d.one]; rfl

lemma lever_mul (u : A → G) :
    d.lever p (fun a => t a * u a) = d.lever p t ≫ᵢ d.lever p u := by
  unfold lever
  spell (p ⊗ₚ d.leaf)
  intro z
  rw [keying_apply, mul]; rfl

lemma lever_inv : d.lever p (fun a => (t a)⁻¹) = (d.lever p t).symm := by
  unfold lever
  spell (p ⊗ₚ d.leaf)
  intro z; rfl

lemma lever_pad :
    (d.pad q).lever p t =
      swL .. ≫ᵢ (d.lever p t).before Y ≫ᵢ swL .. := by
  unfold lever
  dsimp only [pad]
  spell (p ⊗ₚ q ⊗ₚ d.leaf)
  intro z; rfl

lemma pad_comm :
    (d.pad q).lever p t ≫ᵢ (d.lever q s).before X =
      (d.lever q s).before X ≫ᵢ (d.pad q).lever p t := by
  rw [lever_pad]
  unfold lever
  spell (p ⊗ₚ q ⊗ₚ d.leaf)
  intro z
  change (z.1, z.2.1, d.fly (s z.2.1) (d.fly (t z.1) z.2.2)) =
    (z.1, z.2.1, d.fly (t z.1) (d.fly (s z.2.1) z.2.2))
  rw [← mul, ← mul, mul_comm]

lemma lever_join :
    d.lever (p ⊗ₚ q) (fun ab => t ab.1 * s ab.2) ≫ᵢ assoc .. =
    assoc .. ≫ᵢ (d.pad q).lever p t ≫ᵢ (d.lever q s).before _ := by
  rw [lever_pad]
  unfold lever
  spell ((p ⊗ₚ q) ⊗ₚ d.leaf)
  intro z
  rw [Equiv.trans_apply, keying_apply, mul]; rfl

variable [Coherent R]
open BS
variable (F : BS W) (P : BS X) (Q : BS Y)

lemma tug_pad :
    (d.pad q).tug (Q ⊗ₛ F) p t P = (Q ⊗ₛ d.tug F p t P).mv (swL ..) := by
  unfold tug
  rw [lever_pad, mv_seq, mv_swL, mv_seq, mv_before]

lemma pitch_pad (r) :
    (d.pad q).pitch (Q ⊗ₛ F) p t r = d.pitch F p t r := by
  unfold pitch
  rw [tug_pad, ← mv_swL Q 0 F, call_mv, call_tensor]

lemma pitch_turn (H : BS (Y ⊗ᵣ W)) (r) :
    (d.pad q).pitch (H.mv (d.lever q s)) p t r =
      (d.pad q).pitch H p t r := by
  unfold pitch tug
  rw [← mv_before, ← mv_seq, ← pad_comm, mv_seq, call_mv]

lemma pitch_mid (H : BS W) (r) :
    d.pitch (F.mid H) p t r ≤ (d.pitch F p t r + d.pitch H p t r)/2 := by
  unfold pitch tug
  rw [show (0 : BS X) ⊗ₛ F.mid H = ((0 : BS X) ⊗ₛ F).mid (0 ⊗ₛ H) by
        rw [tensor_mid, mid_self], mv_mid]
  apply (call_mix _ _ _ _ (by constructor <;> norm_num) _).trans
  linarith

lemma pitch_pad_add (H : BS (Y ⊗ᵣ W)) (r) :
    (d.pad q).pitch (H + Q ⊗ₛ 0) p t r ≤ (d.pad q).pitch H p t r := by
  have k : (((0 : BS X) ⊗ₛ Q ⊗ₛ 0)).mv ((d.pad q).lever p t) =
      ((0 : BS X) ⊗ₛ Q ⊗ₛ 0) := by
    rw [lever_pad, mv_seq, mv_swL, mv_seq, mv_before, tensor_zero_zero, mv_zero,
      ← tensor_zero_zero (A := X) (B := W), mv_swL]
  unfold pitch tug
  rw [show (0 : BS X) ⊗ₛ (H + Q ⊗ₛ 0) = ((0 : BS X) ⊗ₛ H) + (0 ⊗ₛ Q ⊗ₛ 0) by
        rw [← add_tensor, add_zero], mv_add, k]
  exact call_add ..

lemma tug_pad_cancel (O : BS Y) (ho : Q + O = 0) :
    (d.pad q).tug (Q ⊗ₛ F) p t P + (0 ⊗ₛ O ⊗ₛ 0) =
      (d.pad q).tug (0 ⊗ₛ F) p t P := by
  rw [tug_pad, tug_pad, ← mv_swL O (0 : BS X) (0 : BS W), ← mv_add,
    ← add_tensor, ho, tensor_zero_zero, add_zero]

lemma tug_join :
    ((d.pad q).tug (Q ⊗ₛ F) p t P).mv ((d.lever q s).before X) =
      (d.tug F (p ⊗ₚ q) (fun ab => t ab.1 * s ab.2) (P ⊗ₛ Q)).mv (assoc ..) := by
  unfold tug
  rw [← mv_seq, ← mv_seq _ (d.lever (p ⊗ₚ q) _), lever_join,
    mv_seq _ (assoc ..), mv_assoc]

variable [Finite B] [Nonempty B] [Finite D] [Nonempty D]

lemma scan_fixed (i : Ink T) [i.Good] (g : B → D) (l : Pen) :
    (i.scan q g l ⊗ₛ 0).mv (d.lever q s) = i.scan q g l ⊗ₛ 0 := by
  let := d.leaf.fin
  let := d.leaf.ne
  rw [lever, i.scan_tensor_zero q d.leaf, i.mv_scan]
  rfl

end Dial
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
