/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Board.Tune

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth Matrix

abbrev Swatch (S : Obj.{0}) : Obj := S ⟶ᵢ fixed Bool

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X : C.Obj}
variable {S A : Obj.{0}}

@[internal] def toggle (c : Swatch S) : Swatch S := ★(fun s => !c s)

variable [HIdx S]

@[internal] def zMask (c : Swatch S) : zMat S :=
  ★ᵢ[S](diagonal (fun s => if c s then 1 else 0))

@[internal] def zRot (σ : HPerm S) : zMat S :=
  ★ᵢ[S](Matrix.of (fun s t => if (σ s = t) then 1 else 0))

lemma zHt_mask (c : Swatch S) : zHt (zMask c) = 0 := by
  have h : HFinite S := inferInstance
  standardize with h
  let := Fintype.ofFinite S
  apply le_antisymm _ (zHeight_nonneg _)
  refine zHeight_le.mpr ⟨le_rfl,fun s => ?_⟩
  rw [Finset.sum_eq_single s]
  · rw [diagonal_apply_eq]; split <;> simp
  · intro t _ h; simp [h.symm]
  · simp

lemma zHt_rot (σ : HPerm S) : zHt (zRot σ) = 0 := by
  have h : HFinite S := inferInstance
  standardize with h
  let := Fintype.ofFinite S
  apply le_antisymm _ (zHeight_nonneg _)
  refine zHeight_le.mpr ⟨le_rfl,fun s => ?_⟩
  rw [Finset.sum_eq_single (σ s)]
  · simp
  · intro t _ h; simp [h.symm]
  · simp


omit [HIdx S] in
lemma toggle_toggle (c : Swatch S) : toggle (toggle c) = c := by
  standardize; simp

lemma fits_mask {c : Swatch S} {f g : S ⟶ᵢ A}
    (h : ∀ s, c s = std true → f s = g s) : Fits (zMask c) f g := by
  standardize with h
  intro i j
  rw [diagonal_apply]
  split
  · rename_i e; subst j; simpa using h i
  · simp

lemma zMask_inf [HIdx A] (x : HP S A) (c : Swatch A) :
    hpInf x (zMask c) = zMask (icomp c (hpGet x)) := by
  standardize; exact x.vary_diagonal _

lemma zRot_mul_inv (σ : HPerm S) : zRot σ * zRot σ⁻¹ = 1 := by
  standardize; ext i j
  simp only [mul_apply, one_apply,of_apply,ite_mul,one_mul,zero_mul]; simp

namespace Board
set_option synthInstance.maxSize 4096

def mask (b : Board S X) (c : Swatch S) : X.End :=
  b.seat (zMask c)

def rot (b : Board S X) (σ : HPerm S) : X.Aut :=
  b.mount (zRot σ) (zRot σ⁻¹)

@[legal] theorem legal_mask : Legal (@mask G _ C) := by unfold mask; legal
@[legal] theorem legal_rot : Legal (@rot G _ C) := by unfold rot; legal


namespace Covers

variable {b : Board S X} {ok} (h : b.Covers ok)
include h

lemma ok_mask (c : Swatch S) : ok (zMask c) := h.cheap (by rw [zHt_mask]; trop)

lemma ok_rot (σ : HPerm S) : ok (zRot σ) := h.cheap (by rw [zHt_rot]; trop)

lemma rot_hom (σ : HPerm S) :
    (b.rot σ).hom = b.seat (zRot σ) :=
  h.mount (h.ok_rot _) (h.ok_rot _) (zRot_mul_inv σ)
    (by simpa only [inv_inv] using zRot_mul_inv σ⁻¹)

lemma mask_false : b.mask (iconst S (std false)) = 0 := by
  unfold mask
  refine (congrArg _ ?_).trans h.zero
  standardize; simp

lemma mask_true : b.mask (iconst S (std true)) = 1 := by
  unfold mask
  refine (congrArg _ ?_).trans h.one
  standardize; rfl

lemma mask_add_toggle (c : Swatch S) :
    b.mask c + b.mask (toggle c) = 1 := by
  unfold mask
  rw [← h.add (h.ok_mask _) (h.ok_mask _), ← h.one]
  congr 1
  standardize
  ext i j; simp only [Matrix.add_apply,diagonal_apply,one_apply]
  by_cases e : c i = true <;> simp [e]

lemma mask_idem (c : Swatch S) : b.mask c * b.mask c = b.mask c := by
  unfold mask
  rw [← h.mul (h.ok_mask _) (h.ok_mask _)]
  congr 1; standardize
  simp


lemma mask_toggle (c : Swatch S) :
    b.mask c * b.mask (toggle c) = 0 := by
  apply add_left_cancel (a := b.mask c * b.mask c)
  rw [← mul_add, h.mask_add_toggle,mul_one,add_zero,h.mask_idem]

lemma toggle_mask (c : Swatch S) :
    b.mask (toggle c) * b.mask c = 0 := by
  simpa only [toggle_toggle] using h.mask_toggle (toggle c)

lemma slide_mask {P : zMat S} (hp : ok P)
    {c d : Swatch S} (hf : Fits P c d) :
    b.seat P * b.mask c = b.mask d * b.seat P := by
  unfold mask
  rw [← h.mul hp (h.ok_mask _), ← h.mul (h.ok_mask _) hp]
  congr 1
  standardize with hf
  ext i j
  rw [mul_diagonal,diagonal_mul]
  by_cases e : P i j = 0
  · rw [e,mul_zero,zero_mul]
  rw [hf i j e,mul_comm]

lemma mask_mul_of_le {c d : Swatch S} (hle : ∀ i, c i = std true → d i = std true) :
    b.mask d * b.mask c = b.mask c := by
  unfold mask; rw [← h.mul (h.ok_mask _) (h.ok_mask _)]
  congr 1
  standardize with hle
  rw [diagonal_mul_diagonal]
  congr 1; funext i
  by_cases e : c i = true
  · simp [e,hle i e]
  · simp [e]

end Covers


/-- Focus the operator board on a port. -/
def focus (b : Board S X) (x : HP S A) : Board A X where
  seat P := b.seat (hpInf x P)
  mount P Q := b.mount (hpInf x P) (hpInf x Q)
  seat_legal := by legal
  mount_legal := by legal

@[legal] theorem legal_focus : Legal (@focus G _ C) := by unfold focus; legal

omit [HIdx S] in
lemma focus_seat (b : Board S X) (x : HP S A) (P : zMat A) :
    (b.focus x).seat P = b.seat (hpInf x P) := rfl

lemma focus_mask [HIdx A] (b : Board S X) (x : HP S A) (c : Swatch A) :
    (b.focus x).mask c = b.mask (icomp c (hpGet x)) :=
  congrArg _ (zMask_inf x c)

lemma Covers.focus [HIdx A] {b : Board S X} {ok} (h : b.Covers ok)
    (x : HP S A) : (b.focus x).Covers (fun P => ok (hpInf x P)) := by
  have add (P Q : zMat A) : hpInf x (P+Q) = hpInf x P + hpInf x Q := by
    standardize; exact x.vary_add _ _
  have mul (P Q : zMat A) : hpInf x (P*Q) = hpInf x P * hpInf x Q := by
    standardize; exact x.infM_mul P Q
  have one : hpInf x 1 = 1 := by standardize; exact x.vary_one
  constructor
  · intro P hp; apply h.cheap
    trop only [hp,zHt_inf x P,zHt_nonneg (hpInf x P)]
  · intro P Q hp hq; simp only [focus_seat, add]; exact h.add hp hq
  · intro P Q hp hq; simp only [focus_seat, mul]; exact h.mul hp hq
  · rw [focus_seat,one,h.one]
  · intro P Q hp hq pq qp
    exact Covers.mount h hp hq (by rw [← mul,pq,one]) (by rw [← mul,qp,one])

lemma Fueled.focus [HIdx A] {b : Board S X} (h : b.Fueled)
    (x : HP S A) : (b.focus x).Fueled :=
  ⟨(h.toCovers.focus x).weaken LoadsMat.of_limited (fun hp => hp.inf x)⟩

end Board
end OAI.NumberTheory.RankCircuits.Pas
